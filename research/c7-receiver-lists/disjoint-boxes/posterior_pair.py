"""Exact checks for two-coordinate posterior laws and the resulting rate test."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from receiver_moment import Box


def verify():
    c = Box('0.90096886790241','0.90096886790242')
    poly = lambda t: 8*t**3-4*t**2-4*t+1
    assert Q(3,4)<c.lo<c.hi<1 and poly(c.lo)<0<poly(c.hi)
    beta = (2*c).reciprocal()
    a = (1+2*beta).reciprocal()
    theta = 7*a
    K = [Box(1),beta,Box(0),Box(0),Box(0),Box(0),beta]
    W = [a*k for k in K]
    L = [a*sum(K[i]*K[i-d] for i in range(7)) for d in range(7)]
    # Input is (x, 2x+3z+offset) with uniform x and independent noise z.
    # Every output has the same mass after adding two independent W draws.
    V = range(7)
    triples = list(product(V, repeat=3))
    def syndrome(z, u, v):
        return (3*z-2*u+v)%7
    hist = [Counter() for _ in V]
    for z,u,v in triples:
        if any(t not in (0,1,6) for t in (z,u,v)):
            continue
        hist[syndrome(z,u,v)][sum(t != 0 for t in (z,u,v))] += 1
    # 8c^3-4c^2-4c+1 = 0 gives beta^3-2 beta^2-beta+1 = 0.
    # The zero bin minus every other bin equals this cubic.
    zero = [hist[0][i] for i in range(4)]
    for j in range(1,7):
        assert [zero[i]-hist[j][i] for i in range(4)] == [1,-1,-2,1]
    def G(x,y):
        return K[x%7] if (x+y)%7==0 else Box(0)
    R = {}
    for x,y in product(V,repeat=2):
        g = G(x,y)
        if g.hi:
            R[x,y] = g*(L[x]*L[y]).reciprocal()
    assert set(R)=={(0,0),(1,6),(6,1)}
    cap = Q('2.01')
    assert max(r.hi for r in R.values()) < cap
    # Convolve the prior with G directly for all seven intercepts.
    # Realize the reference posterior at a positive-probability observation.
    def tag(x):
        return tuple(1 if x & (1<<i) else 6 for i in range(3))
    code = [(x,(2*x+3*z)%7,*tag(x),z) for x,z in product(V,(0,1,6))]
    for x,y in combinations(code,2):
        assert any((u-v)%7 in (2,3,4,5) for u,v in zip(x,y))
    for word in code:
        assert all(t in (0,1,6) for t in word[2:])
        assert sum(t!=0 for t in word[2:]) == 3+(word[-1]!=0)
    gains = []
    for j in V:
        prior = [(x,(2*x+3*z+j)%7,W[z]*Q(1,7)) for x,z in product(V,(0,1,6))]
        moment = sum(p*q*G(x-u,y-v) for x,y,p in prior for u,v,q in prior)
        gain = theta*theta*moment
        assert gain.lo > Q('1.00590623') and gain.hi < Q('1.00590624')
        gains.append(gain.bounds())
    formula = 7*a*a*a*a*(1+6*beta*beta)
    assert all(g==formula.bounds() for g in gains)
    eps = Q(1,250)
    tv = Q(1,4000)
    delta = Q('1.00590623')-1-3*cap*tv
    # log(1+t) >= t - t^2/(2(1-eps)) on [-eps,infinity).
    lower = eps*delta-eps**2*(cap-1)**2/(2*(1-eps))
    assert lower > Q(9,10**6)
    # For n/2 pairs, exp(x) >= 1+x is enough for the claimed bound.
    rate = theta.hi/(1+Q(9,2*10**6))
    assert rate < Q('3.317653')
    return dict(conditional_example_size=len(code), syndrome_counts=[[f[i] for i in range(4)] for f in hist],
                ratios={str(k):v.bounds() for k,v in R.items()},
                intercepts_checked=len(gains), reference_mean=formula.bounds(),
                uniform_prior_mean=(a).bounds(), tv_threshold=str(tv),
                mixing=str(eps), minimum_log_gain=Box(lower).bounds(),
                rate_with_full_pairing_upper=Box(rate).bounds())


if __name__=='__main__':
    print(json.dumps(verify(),indent=2))
