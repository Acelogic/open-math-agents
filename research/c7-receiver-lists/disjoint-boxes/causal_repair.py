"""Replay the repair theorem and the short-walk limitation.

Possible errors include missing an internal collision, counting the same
leaf twice, using a common direction after opposite signs, confusing raw
with transmitted distance, and discarding the forced tail displacement.
"""
import json
from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter

if not __debug__:
    raise SystemExit('Run with assertions enabled')

def far(a,b):
    return 2<=(a-b)%7<=5

def mask(x,y):
    return sum(1<<i for i,(u,v) in enumerate(zip(x,y)) if far(u,v))

def ordered_repair():
    # In a 14-vertex instance brute force all edit sets in increasing order.
    p,q = [0,2,0,2,6,1,5], [0,4,0,4,0,3,5]
    letters=p+q
    conflicts=[(x,y) for x,y in combinations(range(14),2)
               if not far(x,y) and not far(letters[x],letters[y])]
    assert conflicts and all(i<7<=j for i,j in conflicts)
    covers=[]
    for count in range(15):
        covers=[c for c in combinations(range(14),count)
                if all(i in c or j in c for i,j in conflicts)]
        if covers:
            break
    assert count==4 and (7,9,11,13) in covers
    assert all((not far(x,y) and not far(letters[x],letters[y]))==
               ((x,y) in conflicts) for x,y in combinations(range(14),2))
    # A two-step instance deliberately has internal collisions. Partition
    # the 98 leaves by their first choice and solve the cover exactly via
    # a disjoint matching saturating an explicit 28-vertex cover.
    # The second output doubles the last input, with one shifted value
    # on four prefixes. This creates both internal and cross collisions.
    removed=set(covers[0])
    vertices=list(product(range(14),range(7)))
    def checks(v):
        a,b=v
        return letters[a], (2*b+int(a in removed and b==0))%7
    def close(u,v):
        return not mask(u,v) and not mask(checks(u),checks(v))
    edges=[(u,v) for u,v in combinations(vertices,2) if close(u,v)]
    cover={v for v in vertices if v[0] in removed}
    assert len(cover)==28 and all(u in cover or v in cover for u,v in edges)
    assert any(u[0]==v[0] for u,v in edges)
    # A maximal greedy matching is not always maximum. Use augmenting
    # paths restricted to the cut formed by this cover.
    match={}
    def augment(u,seen):
        for v in vertices:
            if v in cover or v in seen or not close(u,v):
                continue
            seen.add(v)
            if v not in match or augment(match[v],seen):
                match[v]=u
                return True
        return False
    for u in sorted(cover):
        augment(u,set())
    assert len(set(match.values()))==len(match)==len(cover)==28
    assert all(close(u,v) for v,u in match.items())
    return dict(one_step_edges=conflicts, minimum_edits=count, minimum_covers=covers,
                depth_two=dict(leaves=len(vertices), edges=len(edges), upper=len(cover),
                               lower=len(match), matching=sorted((u,v) for v,u in match.items())))

def countermodel():
    # Check the local triangle proof for every possible nonzero tail entry,
    # every orientation and every root. Other outputs see only the tail bit.
    cases=0
    for a,dx,dy in product(range(1,7),(-1,1),(-1,1)):
        corners=list(product(range(2), repeat=2))
        labels=[((2*dx*i+a*dy*j)%7,dy*j%7) for i,j in corners]
        for root in range(4):
            assert any(mask(labels[root],labels[i])^mask(labels[i],labels[j])^
                       mask(labels[j],labels[root])==1
                       for i,j in combinations(set(range(4))-{root},2))
            cases+=1
    # Full small encoder. Any nonzero tail displacement v has least
    # failing raw weight wt(v) + number of far letters in T v.
    T=[[2,3],[3,2],[1,4]]
    def enc(x):
        return tuple((2*x[i]+a*x[3]+b*x[4])%7 for i,(a,b) in enumerate(T))
    assert enc([1]*5)==(0,)*3
    steps=(-1,0,1)
    failures={}
    for v in product(steps,repeat=2):
        weights=[sum(x!=0 for x in u+v) for u in product(steps,repeat=3)
                 if any(u+v) and not mask(enc(u+v),(0,0,0))]
        if not any(v):
            assert not weights
            continue
        a=enc((0,0,0)+v)
        assert min(weights)==sum(x!=0 for x in v)+mask(a,(0,0,0)).bit_count()
        failures[str(v)]=min(weights)
    # For nonconstant binary-sign tails the dot product with a uniform
    # row of sum -2 is uniform. Check every possible pair of distinct
    # tail coefficients and every fixed residual row sum.
    for a,b,h in product(steps,steps,range(7)):
        if a!=b:
            assert Counter((a*x+b*(h-x))%7 for x in range(7))==Counter(range(7))
    z=Q(1,8)
    ratio20=(1+2*z)**400*((3+4*z)/7)**660/z**177
    assert ratio20<1
    return dict(triangle_cases=cases, toy_check_matrix=T, tail_minima=failures,
                ratio_power_20_numerator=ratio20.numerator,ratio_power_20_denominator=ratio20.denominator)

def numerical():
    c=Q('0.90096886790242')
    poly=lambda y:8*y**3-4*y**2-4*y+1
    assert poly(Q('0.90096886790241'))<0<poly(c)
    th=7*c/(1+c)
    assert th**(86*137-2)<7**(53*137-1)
    return dict(c_upper=str(c), deletion_multiplier=137)

if __name__=='__main__':
    print(json.dumps(dict(repair=ordered_repair(),countermodel=countermodel(),
                          numerical=numerical()),indent=2))
