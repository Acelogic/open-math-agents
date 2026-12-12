"""Exact replay of the signed winding bound and the eight-bit refinement.

Failure modes include reversing a cyclic edge, losing a mask under reflection,
accepting a semidefinite matrix by numerical tolerance, rounding a power
comparison in the wrong direction, ignoring translated affine spaces, and
using the hidden collision itself as a separating edge in the negative example.
"""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Run with assertions enabled")

L = range(7)
upper, lower = Q("3.3176673"), Q("3.317667")
data = Path(__file__).with_name("joint-matrices.json").read_bytes()
tables = json.loads(data)
den = tables["denominator"]
assert den == 10**6


def short(d):
    return (d + 3) % 7 - 3


def winding():
    vectors = [
        [0, 2, -1, 3, -3, 1, -2], [0, 3, 3, 2, -2, -3, -3],
        [0, 0, -3, 2, -2, 3, 0], [0, 2, -3, 1, -1, 3, -2],
        [0, 3, 3, -2, 2, -3, -3], [3, -1, -3, 2, 2, -3, -1],
    ]
    for d in L:
        u, v, p, q, r, t = (sum(a[j] * a[(j+d) % 7] for j in L) for a in vectors)
        h = 178171 + 1090*u + 1025*v
        b = (-1)**(short(d) % 2) * h
        k = [460325, -228767, 0, 0][abs(short(d))]
        assert k-b == 5582*t
        assert 1097*(k+b) == 10801858*p + 14943230*q + 1911966*r
    assert 460325*upper**2318 < 8*178171*7**1428
    assert lower**86 > 7**53
    assert 460325*upper**6535 < 178171*7**4028
    # All signed winding triples, including repetitions.
    count = 0
    for i, j, k in product(L, repeat=3):
        s = short(j-i) + short(k-j) + short(i-k)
        assert s in (-7, 0, 7) and (s % 2 == int(s != 0))
        count += int(s != 0)
    assert count == 84
    return dict(price="460325/178171", scales=76, winding_triples=count)


def label(x, y):
    d = short(y-x)
    i = x if d >= 0 else y
    if abs(d) == 2:
        return 1 << i
    if abs(d) == 3:
        return 128 | (1 << ((i-1) % 7)) | (1 << ((i+2) % 7))
    return 0


def bit(mask, x, y):
    return (mask & label(x, y)).bit_count() % 2


def table_index(mask, perm):
    return sum(bit(mask, perm[i], perm[(i+d) % 7]) << (7*(d-2) + i)
               for d in (2, 3) for i in L)


def positive(a):
    # Bareiss elimination. Positive leading principal minors suffice here.
    assert len(a) == 7 and all(len(row) == 7 for row in a)
    assert all(type(a[i][j]) is int and a[i][j] == a[j][i] for i, j in product(L, repeat=2))
    last = 1
    for i in L:
        pivot = a[i][i]
        assert pivot > 0
        for j, k in product(range(i+1, 7), repeat=2):
            a[j][k], rem = divmod(pivot*a[j][k]-a[j][i]*a[i][k], last)
            assert rem == 0
        last = pivot


def prices():
    assert all(label(x, y) == label(y, x) for x, y in product(L, repeat=2))
    perms = [tuple((s*x+b) % 7 for x in L) for s in (-1, 1) for b in L]
    assert len({table_index(m, tuple(L)) for m in range(256)}) == 256
    costs, used = {}, set()
    for m in range(1, 256):
        key, p = min((table_index(m, perm), perm) for perm in perms)
        used.add(str(key))
        k, h = tables["tables"][str(key)]
        assert all(k[i][i] == k[0][0] for i in L)
        assert all(k[i][j] == 0 for i, j in combinations(L, 2) if abs(short(j-i)) > 1)
        positive([[h[i][j]-den for j in L] for i in L])
        for s in (-1, 1):
            positive([[k[i][j] + s*(-1)**bit(m, p[i], p[j])*h[i][j]
                       for j in L] for i in L])
        costs[m] = Q(k[0][0], den)
        assert 1 < costs[m] < lower
    assert len(used) == 35 and used == set(tables["tables"])
    return costs


@lru_cache(None)
def cheap(price, r):
    # True if this certificate does not guarantee a gain above Delta^(15r/4).
    return price**4 * upper**(86*15*r-4) >= 7**(53*15*r)


def contains_affine(s, r):
    """Search for a translate of an r-dimensional binary subspace."""
    if len(s) < 2**r:
        return False
    if r == 1:
        return True
    # In any direction d of the proposed flat, one half is in the
    # hyperplane with the leading bit of d clear. Pair with the other half.
    directions = {a ^ b for a, b in combinations(s, 2)}
    for d in directions:
        half = {x for x in s if x < (x ^ d) and (x ^ d) in s}
        if contains_affine(half, r-1):
            return True
    return False


def ranks():
    costs = prices()
    counts = {}
    for r in range(1, 9):
        low = {0} | {m for m, cost in costs.items() if cheap(cost, r)}
        assert not contains_affine(low, r)
        counts[r] = len(low)
    assert not any(cheap(cost, 2) for cost in costs.values())
    return dict(masks=len(costs), tables=len(tables["tables"]), matrix_checks=3*len(costs),
                table_sha256=sha256(data).hexdigest(), worst_price=str(max(costs.values())),
                cheap_mask_counts=counts, gain_per_bit="15/4", gain_per_check="15/2")


def negative_example():
    # Reduced to a single pivot x and a common tail parameter y.
    # Every other pivot equals y, so every other output is unchanged.
    def f(x, y):
        return (2*x-2*y) % 7
    assert f(0, 0) == f(1, 1)
    seen = set()
    for a in L:
        x = 4*a % 7
        paths = [[(x, 0), ((x-1) % 7, 1), (x, 1), (x, 0)],
                 [((x+j) % 7, 0) for j in range(8)]]
        for path in paths:
            turn, total = 0, 0
            assert path[0] == path[-1]
            for u, v in zip(path, path[1:]):
                assert all(abs(short(b-a)) <= 1 for a, b in zip(u, v))
                r = short(f(*v)-f(*u))
                assert r in (2, 3)
                turn += r
                total ^= label(f(*u), f(*v))
            assert turn == (7 if len(path) == 4 else 14)
            seen.add(total)
    assert len(seen) == 8
    assert all(any((m & z).bit_count() % 2 for z in seen) for m in range(1, 256))
    return dict(collision=True, separating_walk_labels=sorted(seen), binary_rank=8)



def seed():
    body = (Path(__file__).resolve().parents[1] / "phase-patterns" / "seed367.json").read_bytes()
    words = list(map(tuple, json.loads(body)))
    assert len(set(words)) == len(words) == 367
    assert all(len(w) == 5 and all(v in L for v in w) for w in words)
    # Use disjoint bit ranges for winding, the eight labels, and all far edges.
    def pair(a, b):
        signs = labels = edges = 0
        for k, (x, y) in enumerate(zip(a, b)):
            d = short(y-x)
            signs |= (d % 2) << k
            labels |= label(x, y) << (8*k)
            if abs(d) > 1:
                i = x if d > 0 else y
                edges |= 1 << (14*k + 7*(abs(d)-2) + i)
        assert a == b or edges
        return signs, labels, edges

    basis = [{}, {}, {}]
    rooted = {w: pair(words[0], w) for w in words}
    pairs = 0
    for a, b in combinations(words, 2):
        pairs += 1
        for k, value in enumerate(pair(a, b)):
            v = value ^ rooted[a][k] ^ rooted[b][k]
            while v and v.bit_length() in basis[k]:
                v ^= basis[k][v.bit_length()]
            if v:
                basis[k][v.bit_length()] = v
    result = list(map(len, basis))
    assert result == [5, 40, 70]
    return dict(sha256=sha256(body).hexdigest(), unordered_pairs=pairs,
                winding_rank=result[0], eight_bit_rank=result[1], all_far_edges_rank=result[2])



print(json.dumps(dict(seed=seed(), winding=winding(), refinement=ranks(), counterexample=negative_example()),
                 sort_keys=True, indent=2))
