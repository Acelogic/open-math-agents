"""Replay all translation-invariant two-site direction tests with exact arithmetic.

Only the certificate search used a numerical LP. This replay needs Python's
standard library. Each classification follows from two feasible theta witnesses
and monotonicity under adding edges.
"""
from array import array
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = ((0, 1), (1, -1), (1, 0), (1, 1))
DENOM = 10**8


def unoriented(v):
    return max(v, tuple(-x for x in v))


FREQUENCIES = sorted({unoriented(v) for v in product(range(-3, 4), repeat=2) if v != (0, 0)})
DIRECTIONS = [v for v in FREQUENCIES if v not in BASE]
ZERO_MODES = [k for k in FREQUENCIES if 3 in map(abs, k)]


def scalar(x):
    return (Q(x), Q(0), Q(0))


ZERO, ONE = scalar(0), scalar(1)
COS = (scalar(2), (0, 1, 0), (-2, 0, 1), (1, -1, -1))


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def scale(x, n):
    return tuple(n*a for a in x)


def mul(x, y):
    a, b, c = x
    d, e, f = y
    s, t = b*f+c*e, c*f
    return a*d+s-t, a*e+b*d+2*s-t, a*f+b*e+c*d-s+3*t


def cross(x, y):
    return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3))


def inv(x):
    y = mul(x, (0, 1, 0))
    z = mul(x, (0, 0, 1))
    cof = cross(y, z)
    det = sum(a*b for a, b in zip(x, cof))
    result = tuple(Q(t, det) for t in (cof[0], cross(z, x)[0], cross(x, y)[0]))
    assert mul(x, result) == ONE
    return result


# beta=2 cos(2 pi/7) is the unique root above 1. Its other two real conjugates
# are negative. Reductions use beta^3 = 1+2 beta-beta^2.
def polynomial(x):
    return x**3+x*x-2*x-1


LOW, HIGH = Q(1246979603, 10**9), Q(1246979604, 10**9)
assert polynomial(LOW) < 0 < polynomial(HIGH) and LOW > 1


def positive(x):
    lower = sum(coef*(LOW if coef >= 0 else HIGH)**i for i, coef in enumerate(x))
    assert lower > 0, x


def cosine(k, d):
    j = (k[0]*d[0]+k[1]*d[1]) % 7
    return COS[min(j, 7-j)]


def solve(rows, width):
    """Solve an overdetermined full-column-rank system in Q(beta)."""
    rows = [list(row) for row in rows]
    for col in range(width):
        pivot = next(i for i in range(col, len(rows)) if rows[i][col] != ZERO)
        rows[col], rows[pivot] = rows[pivot], rows[col]
        reciprocal = inv(rows[col][col])
        rows[col] = [mul(x, reciprocal) for x in rows[col]]
        for i, row in enumerate(rows):
            if i != col and row[col] != ZERO:
                rows[i] = [sub(a, mul(row[col], b)) for a, b in zip(row, rows[col])]
    assert all(all(x == ZERO for x in row) for row in rows[width:])
    return [rows[i][-1] for i in range(width)]


def bits(mask):
    return [i for i in range(20) if mask >> i & 1]


def extra(mask):
    assert 0 <= mask < 1 << 20
    return [DIRECTIONS[i] for i in bits(mask)]


def orbit(mask):
    return {sum(1 << DIRECTIONS.index(unoriented((y, s*x) if swap else (s*x, y)))
                for x, y in extra(mask)) for s, swap in product((-1, 1), range(2))}


def equal_witness(row):
    modes = [ZERO_MODES[i] for i in row['frequencies']]
    tests = [*BASE, *extra(row['mask'])]
    weights = solve([[cosine(k, d) for k in modes]+[scalar(-2)] for d in tests], len(modes))
    for w in weights:
        positive(w)
    diagonal = ONE
    for w in weights:
        diagonal = add(diagonal, w)
    factor = sub(ONE, scale(inv(COS[3]), 2))
    assert diagonal == mul(factor, factor)
    for d in tests:
        value = scalar(2)
        for k, w in zip(modes, weights):
            value = add(value, mul(w, cosine(k, d)))
        assert value == ZERO


def strict_witness(row):
    directions = [*BASE, *extra(row['mask'])]
    coeff = row['coeff']
    assert len(directions) == len(coeff)
    for k in [(0, 0), *FREQUENCIES]:
        eig = scalar(DENOM)
        for d, c in zip(directions, coeff):
            eig = add(eig, scale(cosine(k, d), c))
        positive(eig)
    mass = DENOM+2*sum(coeff)
    cost = Q(49*DENOM, mass)
    assert cost < Q(3317667, 10**6)**2
    return mass


def rigid_masks():
    """Images of the product one-letter theta witness under invertible linear maps."""
    result = set()
    for a, b in combinations(FREQUENCIES, 2):
        if (a[0]*b[1]-a[1]*b[0]) % 7 == 0:
            continue
        def vanishes(d):
            return any((k[0]*d[0]+k[1]*d[1]) % 7 in (1, 6) for k in (a, b))
        if all(vanishes(d) for d in BASE):
            result.add(sum(1 << i for i, d in enumerate(DIRECTIONS) if vanishes(d)))
    return result


def catalogue():
    data = json.loads((HERE/'paired-direction-certificates.json').read_text())
    equal = set()
    for row in data['maximal_equal']:
        equal_witness(row)
        for mask in orbit(row['mask']):
            part = mask
            while part:
                equal.add(part)
                part = (part-1) & mask
            equal.add(0)
    count = 1 << len(DIRECTIONS)
    mass = array('I', [0])*count
    strict_sizes = Counter()
    for row in data['minimal_strict']:
        bound = strict_witness(row)
        family = orbit(row['mask'])
        strict_sizes[row['mask'].bit_count()] += len(family)
        for mask in family:
            assert mass[mask] == 0
            mass[mask] = bound
    # At the end, each mask carries the strongest certified kernel of any subset.
    for i in range(20):
        step = 1 << i
        for start in range(0, count, 2*step):
            for m in range(start, start+step):
                if mass[m] > mass[m+step]:
                    mass[m+step] = mass[m]
    same, weakest = Counter(), {}
    for m, value in enumerate(mass):
        assert (value == 0) == (m in equal)
        k = m.bit_count()
        if not value:
            same[k] += 1
        else:
            weakest[k] = min(weakest.get(k, value), value)
    assert same[1] == 20 and same[2] == 170 and max(same) == 8
    extremal = {m for m in equal if m.bit_count() == 8}
    assert len(extremal) == 15 and extremal == rigid_masks()
    cost9 = Q(49*DENOM, min(weakest[k] for k in range(9, 21)))
    assert cost9 < Q(10579, 1000)
    # One deficient pair in twelve scale units is impossible. Among all strict
    # patterns an upper bound of 10.992 is sufficient for asymptotic rigidity.
    theta_upper = Q(33176673, 10**7)
    assert Q(10579, 1000)*theta_upper**1030 < 7**636
    assert max(Q(49*DENOM, v) for v in weakest.values()) < Q(10992, 1000)
    return dict(tests=count, equal=len(equal), strict=count-len(equal),
                equal_by_missing=dict(sorted(same.items())), minimal_strict_by_size=dict(sorted(strict_sizes.items())),
                equal_certificate_orbits=len(data['maximal_equal']), strict_certificate_orbits=len(data['minimal_strict']),
                largest_missing=8, extremal_linear_patterns=len(extremal), cost_at_most_eleven_used=str(cost9),
                strict_cost_by_missing={k:str(Q(49*DENOM, v)) for k, v in sorted(weakest.items())})


def matching_size(edges):
    adj = defaultdict(set)
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    matching = []
    while adj:
        a = min(adj, key=lambda v: (len(adj[v]), v))
        b = min(adj[a], key=lambda v: (len(adj[v]), v))
        matching.append((a, b))
        others = (adj.pop(a) | adj.pop(b))-{a, b}
        for v in others:
            adj[v] -= {a, b}
            if not adj[v]:
                del adj[v]
    assert len({v for e in matching for v in e}) == 2*len(matching)
    return len(matching)


def seed(path):
    words = json.loads(path.read_text())
    assert len({tuple(w) for w in words}) == len(words) == 367
    pairs = {pair: defaultdict(list) for pair in combinations(range(5), 2)}
    for i, j in combinations(range(len(words)), 2):
        delta = [(a-b+3)%7-3 for a, b in zip(words[i], words[j])]
        far = {k for k, v in enumerate(delta) if abs(v) >= 2}
        assert far
        for pair, groups in pairs.items():
            if far.issubset(pair):
                groups[unoriented(tuple(delta[k] for k in pair))].append((i, j))
    results = []
    for pair, groups in pairs.items():
        assert set(groups) == set(DIRECTIONS)
        sizes = sorted(matching_size(groups[d]) for d in DIRECTIONS)
        results.append(dict(sites=pair, private_directions=len(groups), deletions_for_eleven=sizes[8]))
    return results


if __name__ == '__main__':
    seeds = HERE.parent/'phase-patterns'
    print(json.dumps(dict(catalogue=catalogue(), seeds={p:seed(seeds/p) for p in ('seed367.json','seed367-distant.json')}),
                     indent=2, sort_keys=True))
