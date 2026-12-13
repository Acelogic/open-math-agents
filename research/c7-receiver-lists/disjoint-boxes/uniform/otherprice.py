"""A direct second check of the price bound on individual triples.

Evaluate a linear functional on each triple and average over its six
orderings, keeping repetitions. Use all ambient slots in place of
multiplicities of equal digits. Recompute the band and letter selectors
by enumerating the seven possible starts and the seven possible letters.
Check signs of the multiplier debit, divisibility and the constant term.
"""

import itertools as it
from pathlib import Path
import hashlib
import json
import sys

D = 10**28
LETTERS = range(7)
ALL = range(5)
PERM = list(it.permutations(range(3)))


def norm(a, b):
    return min((a % 7, b % 7), (-a % 7, -b % 7))


LABEL = sorted({norm(a, b) for a in LETTERS for b in LETTERS})
PAIR = [(0, x, y) for x, y in LABEL]
assert len(PAIR) == 25
PERMS = [
    [LABEL.index(norm(p[j] - p[i], p[k] - p[i])) for p in PAIR] for i, j, k in PERM
]
DIST = [
    [min((p[i] - p[j]) % 7, (p[j] - p[i]) % 7) for p in PAIR]
    for i, j in it.combinations(range(3), 2)
]
WIDTH = [sum(all((v - r) % 7 < 2 for v in p) for r in LETTERS) for p in PAIR]
MULT = [sum(norm(x, u) == (x, y) for u in LETTERS) for x, y in LABEL]
assert sum(MULT) == 28


def labels(n):
    return it.combinations_with_replacement(range(25), n)


def permute(t):
    return [tuple(sorted(f[a] for a in t)) for f in PERMS]


def admissible(t):
    for d in DIST:
        s = [d[a] for a in t]
        if max(s) == 1 or (len(t) == 5 and max(s) == 3 and sum(s) == 3):
            return False
    return True


def run(folder, gram):
    beta, *rates = [int(s) for s in (folder / "rate.txt").read_text().split()]
    rate_ids = [t for t in labels(3) if admissible(t) and min(permute(t)) == t]
    rates = {
        x: w * (D // (40 * 10**12))
        for t, w in zip(rate_ids, rates, strict=True)
        for x in permute(t)
    }
    assert len(rates) == 2201
    prices = iter(
        int(z) * (D // 10**16) for z in (folder / "eqterms.txt").read_text().split()
    )
    peak, mass = next(prices), next(prices)
    table = {}
    for p in it.combinations_with_replacement(range(4), 5):
        if max(p) == 1 or p == (0, 0, 0, 0, 3):
            continue
        one, two = {}, {}
        constant = next(prices)
        for a in sorted(set(p)):
            for i, (x, _) in enumerate(LABEL):
                if x == a:
                    one[i] = next(prices)
        choices = sorted(set((p[i], p[j]) for i, j in it.combinations(ALL, 2)))
        for a, b in choices:
            for i, (x, _) in enumerate(LABEL):
                for j, (y, _) in enumerate(LABEL):
                    if (x, y) == (a, b) and i <= j:
                        two[i, j] = next(prices)
        debit = 392 * constant
        for i in ALL:
            debit += 56 * sum(
                w * MULT[t] for t, w in one.items() if p[i] == LABEL[t][0]
            )
        for i, j in it.permutations(ALL, 2):
            debit += 8 * sum(
                w * MULT[t] * MULT[u]
                for (t, u), w in two.items()
                if (p[i], p[j]) == (LABEL[t][0], LABEL[u][0])
            )
        bonus = {(0, 0, 0, 0, 2): 136, (0, 0, 0, 1, 2): 17}.get(p, 0) * (D // 50)
        table[p] = (
            constant,
            one,
            two,
            mass + bonus + (peak if not any(p) else 0) - debit,
        )
    assert next(prices, None) is None
    with gram.open() as g:
        G = dict(zip(labels(5), map(int, g), strict=True))

    def value(t):
        p = tuple(LABEL[a][0] for a in t)
        base, one, two, sub = table[p]
        price = G[t] + base + sum(one[a] for a in t)
        if all(LABEL[a][1] == 0 for a in t):
            price += sub
        for i, j in it.combinations(ALL, 2):
            a, b = t[i], t[j]
            price += two[a, b] * (1 + (a == b))
            r = WIDTH[a] * WIDTH[b]
            if r:
                price += r * rates[tuple(t[k] for k in ALL if k != i and k != j)]
        return price

    count = orders = 0
    maximum = -(10**70)
    for t in labels(5):
        if not admissible(t):
            continue
        orb = permute(t)
        if min(orb) != t:
            continue
        count += 1
        length = len(set(orb))
        orders += length
        result = sum(value(q) for q in orb)
        assert result < 0 and (result * length) % 6 == 0
        maximum = max(maximum, result * length // 6)
    upper = -peak - mass * 392 - beta * (D // 10**12)
    assert upper * 20 < 33 * D and count == 18897 and orders == 109574
    return dict(
        columns=count,
        ordered=orders,
        denominator=D,
        upper_numerator=upper,
        margin=-maximum,
        gram_sha256=hashlib.sha256(gram.read_bytes()).hexdigest(),
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    print(json.dumps(run(Path(sys.argv[1]), Path(sys.argv[2])), sort_keys=True))
