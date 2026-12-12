"""Exact end-to-end replay of the fourth-moment obstruction on C7.

Failure modes to guard against: a wrapped neighbor counted on the wrong side,
omitting receivers with multiple preimages, including repetitions incorrectly,
testing a weighted input in place of a set, and rounding the normalizer down.
Compare all small thresholds with the actual convolution and bound both sides
of the Lovasz parameter with integers before checking the large witness.
"""
from itertools import product
from functools import lru_cache
from math import comb, prod
from fractions import Fraction as Q
import json

ALPHABET = (0, 2, 4)
DEN = 10**12
LO, HI = 554958132087, 554958132088


def cubic(b):
    return b**3 - 2*b**2*DEN - b*DEN**2 + DEN**3


def size(n, m):
    return sum(comb(n, i) * 2**(n-i) for i in range(m, n+1))


@lru_cache(maxsize=None)
def increments(s):
    tail = [0]*(s+2)
    for j in range(s, -1, -1):
        tail[j] = tail[j+1]+comb(s,j)
    return [tail[i]**4-tail[i+1]**4 for i in range(s+1)]


@lru_cache(maxsize=None)
def off_center(k):
    # Out of k positions with no center, s present a choice of two letters.
    result = [0]*(k+1)
    for s in range(k+1):
        count = comb(k,s)
        for j,v in enumerate(increments(s)):
            result[j] += count*v
    return result


def numerator(n, b):
    """All thresholds simultaneously, scaled by DEN^(4n)."""
    result = [0]*(n+1)
    for k in range(n+1):
        centers = n-k
        row = [0]*(n+1)
        for z in range(centers+1):
            count = comb(centers,z) << (centers-z)
            for j,v in enumerate(off_center(k)):
                row[z+j] += count*v
        mass = comb(n,k)*(2*b**4)**k*DEN**(4*centers)
        for j,v in enumerate(row):
            result[j] += mass*v
    for m in range(n-1, -1, -1):
        result[m] += result[m+1]
    return result


def direct(n, b):
    kernel = (DEN, b, 0, 0, 0, 0, b)
    words = list(product(ALPHABET, repeat=n))
    assert all((u-v) % 7 not in (0, 1, 6) for u in ALPHABET for v in ALPHABET if u != v)
    sums = [0]*(n+1)
    for y in product(range(7), repeat=n):
        load = [0]*(n+1)
        for x in words:
            load[x.count(2)] += prod(kernel[(v-u) % 7] for u, v in zip(x, y))
        for m in range(n+1):
            sums[m] += sum(load[m:])**4
    for m in range(n+1):
        assert size(n, m) == sum(x.count(2) >= m for x in words)
    return sums


def decimal(x, upper=False):
    scale = 10**10
    z = -(-x*scale//1) if upper else x*scale//1
    return f'{z//scale}.{z%scale:010d}'


def scan(n):
    lower, upper = numerator(n, LO), numerator(n, HI)
    denom_lo = DEN**(3*n)*(DEN+2*LO)**n
    denom_hi = DEN**(3*n)*(DEN+2*HI)**n
    bounds = [(Q(lower[m], size(n,m)*denom_hi), Q(upper[m], size(n,m)*denom_lo)) for m in range(n+1)]
    best = max(range(n+1), key=lambda m: bounds[m][0])
    low, high = bounds[best]
    assert max(x[1] for m,x in enumerate(bounds) if m != best) < low
    assert all(u < 1 or l > 1 for l,u in bounds)
    return dict(n=n, best_minimum_twos=best, words=size(n,best),
                normalized_fourth=[decimal(low),decimal(high,True)],
                above_one=[m for m,(l,_) in enumerate(bounds) if l>1])


def check_shorter(limit):
    """Upper enclosures on all threshold sets through limit, with a common scale."""
    scale = 1 << 1024
    rows = [[0]*(n+1) for n in range(limit+1)]
    for k in range(limit+1):
        poly = off_center(k)
        t = -(-(2*HI**4)**k * scale // DEN**(4*k))
        for n in range(k,limit+1):
            factor = comb(n,k)*t
            for i,value in enumerate(poly):
                rows[n][i] += factor*value
            poly = [2*a+b for a,b in zip(poly+[0], [0]+poly)]
    for n in range(1,limit+1):
        lower = scale*(DEN+2*LO)**n // DEN**n
        tail = cardinality = 0
        for m in range(n,-1,-1):
            tail += rows[n][m]
            cardinality += comb(n,m) << (n-m)
            assert tail < lower*cardinality
    return limit*(limit+3)//2


def main():
    assert DEN//2 < LO < HI < DEN and cubic(LO)>0>cubic(HI)
    for n in range(1,4):
        for b in [LO, HI]:
            assert numerator(n,b) == direct(n,b)
    checks = [scan(n) for n in (176,177,178,179,180)]
    assert checks[2]['n'] == 178 and checks[2]['above_one'] == [86,87]
    print(json.dumps(dict(shorter_thresholds_below_one=check_shorter(177), beta_scaled=[LO,HI,DEN], direct_lengths=[1,2,3],
                          threshold_codes=checks), indent=2))


if __name__ == '__main__':
    main()
