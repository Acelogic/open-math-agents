"""Integer triple counts and rational bounds for the common receiver argument."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
import json

V = range(7)
WEIGHTS = (18, 11, 4, 2)
SEEDS = Path(__file__).resolve().parent.parent / 'phase-patterns'


def cat(t):
    x,y,z = t
    if x == y == z:
        return 0
    d = max(min((u-v)%7, (v-u)%7) for u,v in ((x,y),(x,z),(y,z)))
    if d == 3:
        return 4
    if d == 1:
        return 1
    return 2 if len(set(t)) == 3 else 3


TYPES = {t: cat(t) for t in product(V, repeat=3)}


def replay_seed(file):
    words = [tuple(w) for w in json.loads((SEEDS/file).read_text())]
    assert len(words) == len(set(words)) == 367
    assert all(len(w)==5 and set(w)<=set(V) for w in words)
    assert all(any((a-b)%7 not in (0,1,6) for a,b in zip(u,v))
               for u,v in combinations(words,2))
    # A word triple has a common ternary receiver iff the three pairwise
    # distances are at most two in every site. Equal words are allowed.
    adj = [{j for j,v in enumerate(words) if j >= i and
            all((a-b)%7 not in (3,4) for a,b in zip(u,v))} for i,u in enumerate(words)]
    totals = Counter()
    count = 0
    distinct = 0
    for i,nb in enumerate(adj):
        for j in nb:
            for k in nb & adj[j]:
                t = [TYPES[p] for p in zip(words[i],words[j],words[k])]
                assert 4 not in t
                copies = 1 if i==k else 3 if i==j or j==k else 6
                totals[tuple(t.count(r) for r in range(4))] += copies
                count += copies
                distinct += copies if copies == 6 else 0
    total = sum(m*prod(w**k for w,k in zip(WEIGHTS,nums)) for nums,m in totals.items())
    assert total < 86**5 and distinct > F('10.9215')**5
    relaxation = sum(prod((22,15,4,0,0,4,15)[(x-y)%7] for x,y in zip(u,v))
                     for u,v in product(words, repeat=2))
    assert relaxation > F('91.17')**5 and 3**5+2 < len(words)
    if file=='seed367.json':
        assert F('91.18405')**5 < relaxation < F('91.18406')**5
    return dict(words=len(words), ordered=count, pair_relaxation=relaxation,
                distinct_ordered=distinct,
                histogram_bins=len(totals), weighted_total=total)


# Intervals with rational endpoints. Logarithms use a finite atanh series
# with a geometric majorant on its tail, after exact power-of-two reduction.
def point(x):
    return F(x),F(x)


def plus(*terms):
    return tuple(map(sum,zip(*terms)))


def times(*terms):
    l,h=point(1)
    for a,b in terms:
        v=l*a,l*b,h*a,h*b
        l,h=min(v),max(v)
    return l,h


def inv(x):
    assert x[0]>0
    return 1/x[1],1/x[0]


def series(x):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    s=2*sum(z**i/i for i in range(1,52,2))
    return s, s+2*z**53/(53*(1-z*z))


def logq(x):
    assert x>0
    k=0
    while x>2:
        x/=2
        k+=1
    while x<1:
        x*=2
        k-=1
    return plus(series(x),times(point(k),series(F(2))))


def logv(x):
    # Round endpoints outward to avoid raising huge denominators to powers.
    u=10**14
    return logq(F(x[0]*u//1,u))[0], logq(F(-(-x[1]*u//1),u))[1]


def enclose(x,digits=8):
    m=10**digits
    lo,hi=x[0]*m//1,-(-x[1]*m//1)
    def decimal(n):
        assert n>=0
        return f'{n//m}.{n%m:0{digits}d}'
    return [decimal(lo),decimal(hi)]


def upper(c):
    # Covers by ordinary edges, with each entry (start, multiplicity).
    covers = [[(5,2),(6,9),(0,9),(1,2)], [(6,4),(0,7),(1,4)], [(0,2),(1,2)], []]
    for dist,cover in enumerate(covers):
        for z in V:
            needed = (*WEIGHTS,0)[TYPES[0,dist,z]]
            count = sum(m for start,m in cover if (z-start)%7 in (0,1))
            assert count == needed
    costs = [sum(k for _,k in cover) for cover in covers]
    assert costs == [22,15,4,0]
    # These independent sets attain the one-site upper limits. Rotation
    # and sign preserve both the distance constraint and all four weights.
    choices = [(5,0,2),(6,1),(0,2),()]
    for x,y in product(V,repeat=2):
        delta=(y-x)%7
        d=min(delta,7-delta)
        sign=1 if delta<=3 else -1
        zs=[(x+sign*k)%7 for k in choices[d]]
        assert all((u-v)%7 not in (0,1,6) for u,v in combinations(zs,2))
        assert sum((*WEIGHTS,0)[TYPES[x,y,z]] for z in zs)==costs[d]
        # A trailing 2 separates every such word from both pinned words.
        assert (*WEIGHTS,0)[TYPES[0,0,2]]==2 and TYPES[0,0,4]==4
    # Frequencies 0,1,2,3 represent all real conjugate pairs.
    g1=plus(times(point(2),c,c),point(-1))
    g2=plus(times(point(2),g1,g1),point(-1))
    g3=times(point(-1),c)
    co=[point(1),g1,g2,g3,g3,g2,g1]
    d=plus(times(point(30),c),times(point(-8),g1),point(-22))
    assert 0<d[0]<d[1]<F('0.042')
    const=times(plus(point(60),d),c,inv(plus(point(1),c)))
    for i in (0,1,2):
        nh=plus(point(22),d,times(point(30),co[i]),times(point(8),co[2*i]))
        kh=plus(point(1),times(co[i],inv(c)))
        assert nh[0]>0 and kh[0]>0
        if i:
            assert nh[1]<times(const,kh)[0]
    # At frequency 3 both vanish by the definitions of d and c.
    total=times(point(7),const,c,inv(plus(point(1),c)))
    assert total[1]<F('94.412')
    return dict(edge_costs=costs,diagonal_increment=enclose(d),
                per_word_upper=enclose(const),total_upper=enclose(total))


def translation(c):
    def out(t):
        return (3,2,0,0,0)[TYPES[t]]
    assert sum(map(out,TYPES))==105
    for t in TYPES:
        expanded=sum(out(tuple((x+u)%7 for x,u in zip(t,bit)))
                     for bit in product((0,1),repeat=3))
        assert expanded==(*WEIGHTS,0)[TYPES[t]]
    tags=((0,0),(0,2),(2,0))
    assert all(any((a-b)%7 not in (0,1,6) for a,b in zip(x,y))
               for x,y in combinations(tags,2))
    assert prod((*WEIGHTS,0)[TYPES[t]] for t in zip(*tags))==4
    mean=F(sum((*WEIGHTS,0)[j] for j in TYPES.values()),7**3)
    assert mean==F(120,49)
    # For any original letters the translations just permute the summation.
    for base in TYPES:
        total=sum((*WEIGHTS,0)[TYPES[tuple((x+y)%7 for x,y in zip(base,shift))]]
                  for shift in TYPES)
        assert total==7**3*mean
    theta=times(point(7),c,inv(plus(point(1),c)))
    lower=times(point(mean),theta,theta,theta)
    assert lower[0]>F('89.43008')
    assert F('89.43') < mean*F('3.3176662')**3 < lower[0]
    assert F(89) < mean*F('3.312341')**3 < lower[0]
    return dict(box_identities=343,tag_weight=4, mean=str(mean), translated_triples=7**6,
                threshold_at_theta=enclose(lower), sufficient_upper='89.43')


def bounds():
    c=F('0.90096886790241'),F('0.90096886790242')
    cubic=lambda x:8*x**3-4*x**2-4*x+1
    assert cubic(c[0])<0<cubic(c[1])
    a=times(c,inv(plus(point(1),c)))
    b=times(point(F(1,2)),inv(plus(point(1),c)))
    cos2=plus(times(point(2),c,c),point(-1))
    hmax=inv(times(point(2),c,c))
    diff={0:point(1),1:times(point(-1),c),2:cos2}
    mass={0:a,1:b,-1:b}
    # Compute each local likelihood over all possible common raw outputs.
    per={}
    for t,r in TYPES.items():
        centers=[y for y in V if all((x-y)%7 in (0,1,6) for x in t)]
        assert bool(centers)==(r<4)
        if r==4:
            continue
        f=plus(*(times(*(a if x==y else b for x in t)) for y in centers))
        assert per.setdefault(r,f)==f
    assert len(per)==4
    rates=[times(point(7),a,a,a,inv(per[i])) for i in range(4)]
    assert all(rates[i][1]<rates[i+1][0] for i in range(3))
    # On averaging over seven phases, the linear and cubic harmonic
    # products vanish. Opposite signs are the only surviving quadratic.
    for k in (1,2,3):
        surviving=[w for w in product((-1,1),repeat=k) if 3*sum(w)%7==0]
        assert len(surviving)==(2 if k==2 else 0)
    result=[]
    for h in (point(0),hmax):
        parts=[[] for _ in range(4)]
        for t in product((-1,0,1),repeat=3):
            r=TYPES[tuple(x%7 for x in t)]
            pair=plus(*(diff[abs(x-y)] for x,y in combinations(t,2)))
            val=times(*(mass[x] for x in t),plus(point(1),times(h,pair)))
            assert val[0]>0
            parts[r].append(val)
        law=[plus(*v) for v in parts]
        total=plus(*law)
        assert total[0]<=1<=total[1]
        span=plus(*law[2:])
        assert F('0.3059')<span[0] and span[1]<F('0.3143')
        def score(w):
            return plus(*(times(p,logv(times(point(wi),ri)))
                          for p,wi,ri in zip(law,w,rates)))
        unweighted=score((1,1,1,1))
        weighted=score(WEIGHTS)
        assert unweighted[0]>logq(F('10.9215'))[1]
        assert weighted[0]>logq(F('89.18'))[1]
        result.append(dict(h=enclose(h), law=[enclose(p) for p in law],
                           span_two=enclose(span), log_count=enclose(unweighted),
                           log_weighted_count=enclose(weighted)))
    p=F('0.1836')
    assert plus(times(point(1-p),logv(rates[1])),times(point(p),logv(rates[3])))[1]<logq(F('10.9215'))[0]
    p=F('0.3059')
    assert plus(times(point(1-p),logv(rates[0])),times(point(p),logv(rates[2])))[0]>logq(F('8.183'))[1]
    return dict(translation=translation(c), upper=upper(c), ordered_local_triples=len(TYPES), classes=[list(TYPES.values()).count(i) for i in range(5)],
                rate_factors=[enclose(x) for x in rates], endpoints=result,
                lower_bounds={'weighted':'89.18','span_0.1836':'10.9215','span_0.3059':'8.183'})


if __name__=='__main__':
    print(json.dumps(dict(weights=WEIGHTS, rational_certificate=bounds(),
                          seeds={f:replay_seed(f) for f in ('seed367.json','seed367-distant.json')}),indent=2))
