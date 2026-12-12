"""Exact replay for the exceptional changes in SEAM-FACES.md.

Failure modes include a near pair in the decimal alphabet, forgetting the
wraparound edge, using more than the allowed check length, ternary columns
equal up to sign, and treating a collision on 3 seams as one on 2 seams.
Test the complete encoder at scale 20 with the explicit colliding messages.
"""
from itertools import combinations, product
from math import comb
from fractions import Fraction as Q
import json

if not __debug__:
    raise SystemExit("Keep assertions enabled")


def receives_together(a, b):
    return all({x, (x+1) % 7} & {y, (y+1) % 7}
               for x,y in zip(a,b,strict=True))


def digits(num, base, length):
    result = []
    for _ in range(length):
        num, digit = divmod(num,base)
        result.append(digit)
    assert num == 0
    return tuple(result)


alphabet = [tuple(map(int,w)) for w in "00 12 24 26 32 44 46 51 63 65".split()]
assert len(alphabet) == 10
assert all(not receives_together(x,y) for x,y in combinations(alphabet,2))
assert all(not receives_together((x,),(y,)) for x,y in combinations([0,2,4],2))
assert [(x,y) for x,y in combinations(range(7),2)
        if receives_together((x,),(y,)) and x%2 == y%2] == [(0,6)]
assert 2**53 < 10**16
assert (2*Q(513,512)**53)**4 < 3**3
assert 212 > Q(7,2)**4
assert 53*20 >= 1024 and Q(51,20)**33 < Q(11,5)**53

t = 20
m = 53*t
r = (3*t+3)//4
free = 33*t-32*t-r
columns = [(1,)+digits(i,3,r-1) for i in range(m)]
assert all(any(v) for v in columns)
# A nonzero linear combination on two sites vanishes exactly for
# proportional columns. First entry one reduces this to equality.
assert all(v != w for v,w in combinations(columns,2))
assert all(sum(row)%3 == 0 for row in zip(*columns[:3]))


def encode(raw):
    assert len(raw) == m and all(0 <= x < 7 for x in raw)
    mask = sum((x%2) << i for i,x in enumerate(raw))
    first = tuple(a for d in digits(mask,10,16*t) for a in alphabet[d])
    second = tuple(2*(sum(v for v,x in zip(row,raw,strict=True) if x==6)%3)
                   for row in zip(*columns))
    checks = first + second + (0,)*free
    assert len(checks) == 33*t
    return raw + checks


x = (0,)*m
for weight in (1,2,3):
    y = (6,)*weight + x[weight:]
    assert receives_together(x,y)
    assert receives_together(encode(x),encode(y)) == (weight == 3)
assert not receives_together(encode(x),encode((1,)+x[1:]))
assert encode(x)[m:] == encode((6,6,6)+x[3:])[m:]
print(json.dumps(dict(scale=t, raw=m, checks=33*t, parity_letters=32*t,
                      ternary_letters=r, free_letters=free, seam_limit=t//10,
                      checked_column_pairs=comb(m,2), linear_family_dimension=free*m,
                      colliding_nonzero_positions=[0,1,2], raw_change=[0,6],
                      check_changes=0), indent=2, sort_keys=True))
