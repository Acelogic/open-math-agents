"""Rational replay of the hidden-key construction and the small-section budgets."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
from math import prod
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from receiver_moment import Box
from parity_sections import bounds, THETA, KAPPA, COS2, ONE, add, mul, inv, scale, power, check, SUPPORT


def series(x):
    assert 1<=x<=2
    y=(x-1)/(x+1)
    v=2*sum(y**i/i for i in range(1,46,2))
    return Box(v, v+2*y**47/(47*(1-y*y)))


def log(x):
    x=Q(x)
    assert x>0
    k=0
    while x>2:
        x/=2
        k+=1
    while x<1:
        x*=2
        k-=1
    return series(x)+k*series(Q(2))


def upper(x):
    u=10**8
    t=-(-x.hi*u//1)
    return ('-' if t<0 else '')+f'{abs(t)//u}.{abs(t)%u:08d}'


def key():
    a=Box(*bounds(THETA))*Q(1,7)
    b=(1-a)*Q(1,2)
    W=[a,b,Box(0),Box(0),Box(0),Box(0),b]
    code=[(x,(2*x)%7) for x in range(7)]
    assert all(x==y or any((p-q)%7 in (2,3,4,5) for p,q in zip(x,y))
               for x,y in product(code,repeat=2))
    # Joint masses of a key letter and the two noisy tag outputs.
    prob=Box(0)
    for i,j in product(range(7),repeat=2):
        v=[W[i-x]*W[j-y]*Q(1,7) for x,y in code]
        prob+=sum(t*t for t in v)*sum(v).reciprocal()
    assert prob.hi<Q('0.823')
    return prob.bounds(9)


def budgets():
    N, r, s, b, d=86000000,6000,500,700,50
    n=N-2*r-s-b
    m=53000000-r-s
    assert n==85986800 and m==52993500
    assert N==86*10**6 and m+r+s==53*10**6
    assert Q('3.3176672')<bounds(THETA)[0]<bounds(THETA)[1]<Q('3.31766721')
    assert bounds(KAPPA)[1]<Q('2.11')
    assert (n*log('3.31766324')-m*log(7)).hi<0
    assert (n*log('3.31766325')-m*log(7)).lo>0
    deficit=n*log('3.31766721')-m*log(7)
    assert deficit.hi<103
    # Sum_{j <= d} binom(n,j) B^j <= (e B n/d)^d by z=d/(Bn).
    joint=deficit+r*log('0.823')+d*(1+log(Q(211*n,100*d)))
    header=s*log(3)+b*log(Q(3,7))
    raw=d*(1+log(Q(6*N,d)))-s*log(7)
    paths=log(d)+d*log(7)-129
    assert joint.hi< -258 and header.hi< -43 and raw.hi< -115 and paths.hi< -27
    # A known seed also gives an unconditional family with the same privacy
    # property, using a larger primary key per payload symbol.
    seed=json.loads((Path(__file__).resolve().parent.parent/'phase-patterns/seed367.json').read_text())
    assert len(seed)==367 and all(len(x)==5 and all(y in range(7) for y in x) for x in seed)
    assert all(any((x-y)%7 in (2,3,4,5) for x,y in zip(u,v))
               for i,u in enumerate(seed) for v in seed[:i])
    n0,r0,d0=100000,12000,10
    seed_sum=n0*log('3.31766721')-(n0//5)*log(367)+r0*log('.823')+d0*(1+log(Q(211*n0,100*d0)))
    assert seed_sum.hi < -380
    return dict(payload=n,inputs=m,primary_letters=r,outer_inputs=s,outer_checks=b,
                total=N,probes=d,rate_interval=['3.31766324','3.31766325'],
                logarithmic_upper_bounds={k:upper(v) for k,v in
                dict(deficit=deficit,joint=joint,header=header,raw=raw,adaptive=paths,
                     seed_joint=seed_sum).items()})


def parity_budget():
    # A letter weight w(q)=(c+cos(2 pi q/7))/(1+c).
    w=[mul(add(COS2[i],scale(COS2[3],-1)),inv(add((2,0,0),scale(COS2[3],-1)))) for i in range(7)]
    assert w[0]==ONE and w[3]==w[4]==(0,0,0)
    gains={}
    for k in range(1,6):
        vals=[]
        for x in product((1,2,3),repeat=k):
            if len(set(x))==3:
                continue
            val=(0,0,0)
            for j in range(7):
                p=ONE
                for y in x:
                    p=mul(p,w[j*y%7])
                val=add(val,p)
            vals.append(bounds(val)[0])
        gains[k]=min(vals)
    targets={3:Q('1.204'),4:Q('1.0729'),5:Q('1.01757')}
    for k,gain in targets.items():
        assert min(gains[j] for j in range(1,k+1))>gain
        for name,reps in SUPPORT.items():
            if len(name)<=k and name in ('123','1123','11123'):
                data=check(name,reps)
                assert Q(data['relative_to_full'][1])*gain<1
    rate=log('3.31766721')-Q(53,86)*log(7)
    factors={3:4800,4:1840,5:456}
    for k,gain in targets.items():
        assert (log(gain)-factors[k]*rate).lo>0
    # A counterexample to naive multiplication for overlapping rows.
    x=(0,1,1)
    y=(3,4,3)
    def mass(a,b):
        p=ONE
        for u,v in zip(x,y):
            p=mul(p,w[(a*u+b*v)%7])
        return p
    total=lambda L:tuple(sum(i) for i in zip(*L))
    union=total([mass(a,b) for a,b in product(range(7),repeat=2)])
    separate=mul(total([mass(a,0) for a in range(7)]),total([mass(0,b) for b in range(7)]))
    assert bounds(union)[1]<bounds(separate)[0]
    return dict(disjoint_denominators=factors,overlap_ratio=Box(*bounds(mul(union,inv(separate)))).bounds(8))


def finite_example():
    # Exhaustive example with a rational channel on the same three letters.
    # A linear shift has uniform differences on every two distinct keys.
    V = list(product(range(7), repeat=2))
    C = [(i,2*i%7) for i in range(7)]
    K = [9,5,0,0,0,0,5]
    post = [[K[i-x]*K[j-y] for x,y in C] for i,j in V]
    by = [sum(row) for row in post]
    assert min(by)>0 and sum(by)==7*19**2
    coll = sum(Q(sum(x*x for x in row),w) for row,w in zip(post,by))/sum(by)
    expected,actual = Q(0),Q(0)
    codes = []
    for a,b in V:
        code = [(u,v,(x+a*u)%7,(y+b*u)%7) for u,v in C for x,y in C]
        assert len(set(code))==49
        assert all(any((x-y)%7 in (2,3,4,5) for x,y in zip(word,earlier))
                   for j,word in enumerate(code) for earlier in code[:j])
        codes.append(code)
    for raw in product((0,1),repeat=2):
        def row(word):
            return [prod(int(x==y) if fixed else K[y-x]
                         for x,y,fixed in zip(word,out,raw)) for out in V]
        single = [row(x) for x in C]
        norm = 7*19**(2-sum(raw))
        base = [sum(v) for v in zip(*single)]
        assert sum(base)==norm
        predicted = (49*Q(sum(x*x for x in base),norm**2)-1)*coll
        observed = Q(0)
        for code in codes:
            # Distribution of raw/noisy outputs for each key by direct counting.
            mix = [[sum(v) for v in zip(*(row(x[2:]) for x in code if x[0]==u))] for u in range(7)]
            for weights,w in zip(post,by):
                counts = [sum(a*b for a,b in zip(col,weights)) for col in zip(*mix)]
                assert sum(counts)==norm*w
                observed += Q(w,sum(by)*len(codes))*(49*Q(sum(v*v for v in counts),(norm*w)**2)-1)
        assert observed==predicted
        expected+=predicted
        actual+=observed
    return dict(codes=len(codes), words_each=49, tested_subsets=4,
                reference_noise=[9,5,5], predicted=str(expected), measured=str(actual))


if __name__=='__main__':
    print(json.dumps(dict(key_collision=key(),construction=budgets(),sections=parity_budget(),example=finite_example()),indent=2))
