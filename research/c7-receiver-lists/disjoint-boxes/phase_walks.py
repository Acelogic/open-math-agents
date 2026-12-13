"""Exact replay of the rank-six packet and phase walks on seven-cycle codes.

Failure modes include interchanging input/output differences, using a near
symbol in place of a far reset, counting a hold as a return, insisting on
return to the *same phase*, counting reachable cycles at unrelated words,
and treating the three phases as a basis. The small cases also use a
separate fixed point calculation for each original word.
"""

from array import array
from collections import Counter
from fractions import Fraction
from math import comb
from hashlib import sha256
from itertools import product
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Run with assertions enabled")

HERE = Path(__file__).resolve().parent
TEN = [(0, 0), (0, 2), (1, 4), (2, 0), (2, 2), (3, 4), (4, 1), (4, 6), (5, 3), (6, 5)]
TRIPLE = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]


def rank2(rows):
    pivots = {}
    for v in rows:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def rank_fraction_free(rows):
    rows = [list(r) for r in rows]
    r = 0
    for j in range(len(rows[0])):
        k = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        for i in range(r + 1, len(rows)):
            a, b = rows[r][j], rows[i][j]
            if b:
                rows[i] = [a * x - b * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def block(d):
    # d = receiver minus sender, high symbol first.
    return [
        [int(d == 0) - int(d == 1), int(d == 1) - int(d == 6)],
        [(-1) ** d if d else 0, int(d == 0) - int(d == 6)],
    ]


def small_matrix(code):
    n = len(code[0])
    bits = list(product(range(2), repeat=n))
    rows = []
    for y in code:
        for r in bits:
            row = []
            for x in code:
                b = [block((v - u) % 7) for u, v in zip(x, y)]
                for c in bits:
                    value = 1
                    for f, i, j in zip(b, r, c):
                        value *= f[i][j]
                    row.append(value)
            rows.append(row)
    return rows


def packet():
    mat = small_matrix([(i,) for i in range(7)])
    assert rank_fraction_free(mat) == 6
    assert rank2(sum((v % 2) << i for i, v in enumerate(row)) for row in mat) == 6
    # Scale by 2^b and clear the denominator. The target is 2^b I.
    sizes = []
    for b in (0, 1, 2, 6, 16):
        q = 1 << b
        rows = [
            [a * (q ** (1 + j % 2 - i % 2)) for j, a in enumerate(row)]
            for i, row in enumerate(mat)
        ]
        assert rank_fraction_free(rows) == 6
        error = 0
        for i, row in enumerate(rows):
            for j, a in enumerate(row):
                if i // 2 == j // 2:
                    assert a == q * int(i == j)
                if 2 <= (i // 2 - j // 2) % 7 <= 5:
                    error += a * a
        assert error == 28
        sizes.append(dict(denominator=q, scaled_error_square=error, rank=6))
    actual = small_matrix(TEN)
    assert len(actual) == 40
    rational = rank_fraction_free(actual)
    binary = rank2(sum((v % 2) << i for i, v in enumerate(row)) for row in actual)
    assert rational == binary == 36
    # From x=00 to y=12 the first position contributes q, the
    # second 1/q. No gain in the squared magnitude of this entry.
    assert block(1)[0][1] * block(2)[1][0] == 1
    return dict(scales=sizes, ten_dimensions=len(actual), ten_Q=rational, ten_F2=binary)


def digits(v, n):
    assert 0 <= v < 7**n
    return tuple(v // (7**k) % 7 for k in range(n))


def links(code, phases):
    # Index a vertex by word * 3^n + its lexicographic phase index.
    n = len(code[0])
    span = len(phases)
    edges = [array("I") for _ in range(span * len(code))]
    cache = {}
    for j, y in enumerate(code):
        assert len(y) == n and all(0 <= u < 7 for u in y)
        for i, x in enumerate(code):
            if i == j:
                continue
            delta = tuple((v - u) % 7 for u, v in zip(x, y))
            assert any(2 <= d <= 5 for d in delta)
            if delta not in cache:
                moves = []
                for a, m in enumerate(phases):
                    b = 0
                    for p, d in zip(m, delta):
                        if d in (0, 1, 6):
                            b = 3 * b + (p + (d if d != 6 else -1)) % 3
                        elif p:
                            b *= 3
                        else:
                            break
                    else:
                        moves.append((a, b))
                far = sum(2 <= d <= 5 for d in delta)
                assert len(moves) == 2**far * 3 ** (n - far)
                cache[delta] = moves
            for a, b in cache[delta]:
                edges[i * span + a].append(j * span + b)
    return edges


def classify(edges, span):
    """Tarjan, then propagate the word sets of reachable cyclic components."""
    n = len(edges)
    disc, low, comp = [-1] * n, [-1] * n, [-1] * n
    count = 0
    active = []
    labels = []
    sizes = []
    for root in range(n):
        if disc[root] != -1:
            continue
        stack = [(root, 0)]
        while stack:
            v, index = stack[-1]
            if not index:
                disc[v] = low[v] = count
                count += 1
                active.append(v)
            if index < len(edges[v]):
                w = edges[v][index]
                stack[-1] = (v, index + 1)
                if disc[w] < 0:
                    stack.append((w, 0))
                elif comp[w] < 0:
                    low[v] = min(low[v], disc[w])
                continue
            stack.pop()
            if stack:
                prev = stack[-1][0]
                low[prev] = min(low[prev], low[v])
            if disc[v] != low[v]:
                continue
            group = []
            while True:
                w = active.pop()
                comp[w] = len(labels)
                group.append(w)
                if w == v:
                    break
            label = 0
            for x in group:
                if len(group) > 1:
                    label |= 1 << (x // span)
                for t in edges[x]:
                    assert comp[t] >= 0
                    if comp[t] != len(labels):
                        label |= labels[comp[t]]
            labels.append(label)
            sizes.append(len(group))
    assert count == n and not active
    bad = [not (labels[comp[v]] >> (v // span) & 1) for v in range(n)]
    return bad, sizes


def direct(edges, span):
    # For each destination word, form the return relation on its phases
    # by stopping every path at its first positive return. Delete phases
    # that have no remaining successor until the greatest fixed point.
    for start in range(0, len(edges), span):
        ret = {}
        for p in range(start, start + span):
            seen = set()
            stack = list(edges[p])
            ret[p] = set()
            while stack:
                q = stack.pop()
                if q in seen:
                    continue
                seen.add(q)
                if start <= q < start + span:
                    ret[p].add(q)
                else:
                    stack.extend(edges[q])
        good = set(ret)
        while (nxt := {p for p in good if ret[p] & good}) != good:
            good = nxt
        for p in ret:
            yield p not in good


def tensor(a):
    u, width = 1, 1
    for p in a:
        u = (u if p != 0 else 0) | ((u << width) if p != 1 else 0)
        width *= 2
    return u


def replay(code):
    n = len(code[0])
    phases = list(product(range(3), repeat=n))
    span = len(phases)
    edges = links(code, phases)
    bad, parts = classify(edges, span)
    if len(edges) <= 1000:
        assert bad == list(direct(edges, span))
    dims = []
    hist = []
    for start in range(0, len(edges), span):
        missed = bad[start : start + span]
        r = rank2(tensor(a) for a, b in zip(phases, missed) if b)
        assert sum(missed) * 2**n <= span * r
        dims.append(r)
        hist.append(sum(missed))
    assert sum(dims) <= 6**n and sum(bad) <= 9**n
    assert all(bad[i * span] for i in range(len(code)))
    return dict(
        length=n,
        words=len(code),
        states=len(edges),
        moves=sum(map(len, edges)),
        cyclic_components=sum(k > 1 for k in parts),
        largest_component=max(parts),
        transient=sum(bad),
        dimension=sum(dims),
        words_by_count=sorted(Counter(hist).items()),
        words_by_dimension=sorted(Counter(dims).items()),
        status_sha256=sha256(bytes(bad)).hexdigest(),
    )


def outputs(C):
    n = len(C[0])
    S = {
        tuple((x[i] + a[i]) % 7 for i in range(n))
        for x in C
        for a in product(range(2), repeat=n)
    }
    assert len(S) == len(C) * 2**n
    return sorted(S, key=lambda v: (v.count(0), v))


def analyze(C):
    S = outputs(C)
    n = len(S[0])
    ranks = []
    R = sorted(product(range(7), repeat=n), key=lambda a: (a.count(0), a))
    index = {v: j for j, v in enumerate(R)}
    for t in range(n):
        V = {}
        L = sum(comb(n, j) * 6 ** (n - j) for j in range(t + 1))

        for x in S:
            col = sum(
                1 << j
                for a in product(*[(b,) if b else range(7) for b in x])
                if (j := index[a]) < L
            )

            while col:
                k = col.bit_length()
                if k in V:
                    col ^= V[k]
                else:
                    V[k] = col
                    break
        ranks.append([L, len(V), len(S) - len(V)])
        if len(V) == len(S):
            break
    return ranks


def profile_experiment():
    # Check every output vertex and every allowed high-order basis row.
    # The two axis convention is high digit first for TEN, low digit first for FIVE.
    sample = [digits(int(k), 5) for k in (HERE / "pair-five.txt").read_text().split()]
    ranks = [analyze(TEN), analyze(sample)]
    assert ranks == [
        [[36, 36, 4], [48, 40, 0]],
        [[7776, 7776, 3968], [14256, 11744, 0]],
    ]
    # A low-rate family with a large parity subset.
    six = [(1, 4), (3, 4), (4, 1), (4, 6), (5, 3), (6, 5)]
    cross = {(a, b) for a, b in product(range(7), repeat=2) if (a == 5) ^ (b == 5)}
    assert len(cross) == 12 and len(outputs(six)) == 24 and cross <= set(outputs(six))
    assert all(
        sum((i, j) in cross for i in (a, b) for j in (c, d)) % 2 == 0
        for a, b, c, d in product(range(7), repeat=4)
    )
    assert Fraction(5, 6) ** 24 * Fraction(3, 2) ** 10 < Fraction(20, 21) ** 3
    assert Fraction(3, 4) ** 3 * 2 < Fraction(20, 21) ** 3
    assert 6**9 < Fraction(1207, 1000) ** 86
    assert 367**13 < Fraction(2442, 1000) ** 86
    # Nonzero label counts within the three designated regions.
    # Repeat counts are arbitrary. Verify one copy after clearing all
    # fractional exponents, which propagates by multiplication.
    regions = []
    for sites, a, b, w, active, v in [
        (86, 11, 3, Fraction(4, 15), 13, Fraction(3, 4)),
        (53, 7, 6, Fraction(2, 15), 8, Fraction(1, 3)),
        (33, 1, 12, Fraction(1, 66), 5, Fraction(1, 10)),
    ]:
        ratio = ((6 + w) ** sites * 7 ** (86 - sites) / (2**86 * 7**53)) ** b / w**a
        assert ratio < Fraction(20, 21) ** b
        p = Fraction(3968, 11744)
        balanced = (1 - p + p * v) ** (b * active) / v**a
        assert balanced < Fraction(11, 12) ** b
        regions.append(
            dict(
                positions=sites,
                threshold=f"{a}/{b}",
                weight=str(w),
                active=active,
                balanced_weight=str(v),
                balanced_price_power=str(balanced),
            )
        )
    assert 3 * Fraction(20, 21) ** 23 < 1
    # For k>=10^8, (1+8*k/7)^(7*367) (1+5*k/7)^(7*367)
    # is <= (80/77)^k. Bound by (2*k)^5138, compare logarithms
    # using powers of two at the base case, then compare one-step growth.
    k = 10**8
    assert 80**20 > 2 * 77**20 and 2 * k < 2**28 and 28 * 5138 < k // 20
    assert Fraction(k, k - 5138) < Fraction(80, 77)
    return dict(
        ten=ranks[0],
        five=ranks[1],
        six=six,
        cross_size=len(cross),
        axes=regions,
        balanced_from=k,
    )


def main():
    cases = {
        "separated_grid": list(product([0, 2, 4], repeat=3)),
        "triangle": TRIPLE,
        "slope_two": [(i, 2 * i % 7) for i in range(7)],
        "ten": TEN,
        "product": [x + y for x in TEN for y in TRIPLE],
        "five": [
            digits(int(line), 5)
            for line in (HERE / "pair-five.txt").read_text().split()
        ],
    }
    result = {key: replay(code) for key, code in cases.items()}
    assert result["separated_grid"]["transient"] == 9**3
    assert result["separated_grid"]["dimension"] == 6**3
    assert result["triangle"]["transient"] == 36
    assert (
        result["product"]["transient"]
        == result["ten"]["transient"] * result["triangle"]["transient"]
    )
    for key, words in (("slope_two", 7), ("ten", 10), ("five", 367)):
        assert (
            result[key]["transient"]
            == result[key]["dimension"]
            == result[key]["words"]
            == words
        )
    assert result["five"]["moves"] == 11271288
    print(
        json.dumps(
            dict(matrix=packet(), walks=result, grids=profile_experiment()),
            sort_keys=True,
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
