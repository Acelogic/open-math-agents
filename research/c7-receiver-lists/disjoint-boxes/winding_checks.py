"""End-to-end exact replay of winding, alphabet reduction, and tail bounds.

Failures to detect include a wrong orientation at the cut, a missed winding
triangle, a false fifth-letter separation, counting unordered pairs, using
a matrix on forbidden entries, and trusting floating-point semidefiniteness.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product, combinations
from math import lcm
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Run with assertions enabled")

here = Path(__file__).resolve().parent
L = range(7)
steps = (-1,0,1)

def lift(v):
    return (v+3)%7-3

def near(a,b):
    return abs(lift(b-a))<=1

def winding(a,x,y):
    r=lift(x-a)+lift(y-x)+lift(a-y)
    assert r in (-7,0,7)
    return int(r!=0)

def plus(x,d):
    return tuple((a+b)%7 for a,b in zip(x,d))

def scalar():
    bounds=Q('3.3176673')
    assert 2**561*bounds**2739 < 2**5300
    assert 5*bounds**12204 < 2**6*7**7520
    assert Q('3.317667')**86 > 7**53
    count=Counter()
    for a,x,y in product(L,repeat=3):
        r=winding(a,x,y)
        assert r == (abs(lift(x-a)-lift(y-a))>3)
        count[r]+=1
    assert count[1]==84
    for u in range(-3,4):
        assert (abs(u)<=1)==(u%5 in (0,1,4))
    assert Q(37,250) < Q(1,2)
    # h(37/250)<(20/33) log(2), cleared of logarithms.
    assert 250**(250*33) < 2**(20*250)*37**(37*33)*213**(213*33)
    assert Q(4,3)*Q(37,250)**2>Q(29,1000)
    return dict(triples=dict(sorted(count.items())), budget_multiplier=71,
                cube_winding_lower="29/1000")

def causal_example():
    # A common two-input check block handles a binary prefix.
    P=[(0,0),(6,5),(6,3),(5,1),(4,6),(4,4),(3,2),(2,6),(2,4),(1,2)]
    assert all(any(not near(a,b) for a,b in zip(x,y)) for x,y in combinations(P,2))
    s=(0,1,2,3,4,0,1)
    F={(z,a,b):P[5*z+(s[a]+2*s[b])%5] for z,a,b in product(range(2),L,L)}
    close=0
    for x,y in combinations(F,2):
        if all(near(a,b) for a,b in zip(x,y)):
            close+=1
            assert any(not near(a,b) for a,b in zip(F[x],F[y]))
    return dict(messages=len(F),pairs=len(F)*(len(F)-1)//2,near_pairs=close,
                output_palette=len(set(F.values())))

def test_lifts():
    # Full three-letter domains. Recover the period on every axis,
    # then integrate on the restricted grid using all near steps.
    checks=[lambda x:sum(x)%7,
            lambda x:(x[0]+(x[1]==0)+(x[2]==1))%7,
            lambda x:max(abs(lift(a)) for a in x),
            lambda x:(2*x[0]+x[1])%7]
    data=[]
    V=list(product(L,repeat=3))
    for f in checks:
        axes=[]
        for j in range(3):
            d=[int(j==i) for i in range(3)]
            periods=set()
            for x in V:
                total=0
                for _ in L:
                    y=plus(x,d)
                    total+=lift(f(y)-f(x))
                    x=y
                assert total%7==0
                periods.add(total//7)
            assert len(periods)==1
            axes.append(periods.pop())
        assert sum(map(abs,axes))<=3
        # On a clique it suffices to test triangles through one corner.
        for x in V:
            T=[plus(x,u) for u in product((0,1),repeat=3)]
            assert all(not winding(f(x),f(y),f(z)) for y,z in combinations(T,2))
        U={x for x in V if all(not e or a<2 for e,a in zip(axes,x))}
        root=(0,)*3
        h={root:0}
        queue=[root]
        edges=0
        for x in queue:
            for d in product(steps,repeat=3):
                y=plus(x,d)
                if y not in U:
                    continue
                z=h[x]+lift(f(y)-f(x))
                if y not in h:
                    h[y]=z
                    queue.append(y)
                assert h[y]==z
                assert near(f(x),f(y))==((h[x]-h[y])%5 in (0,1,4))
                edges+=1
        assert set(h)==U
        data.append(dict(degree=axes,slab_size=len(h),ordered_steps=edges))
    return data

def matrix_certificates():
    file=here/'winding-matrices.json'
    raw=json.loads(file.read_text())
    scale=raw['scale']
    assert scale==10**9
    V=list(product(L,repeat=2))
    assert len(raw['certificates'])==2
    records=[]
    for c in raw['certificates']:
        t,cost,d=map(Q,(c['t'],c['cost'],c['threshold']))
        assert (t,cost,d)==[(Q('0.97'),Q('10.952204'),Q(4,25)),
                            (Q('1.02'),Q('11.078643'),Q(1,3))][len(records)]
        D=lcm(scale,cost.denominator,(cost/t).denominator)
        A=[[-D]*49 for _ in V]
        k=0
        for i,(a,b) in enumerate(V):
            # Index 3 is zero on the centered interval from -3 through 3.
            w=winding(3,a,b)
            diag=D*cost/t**w
            assert diag.denominator==1
            A[i][i]+=int(diag)
            for j,(x,y) in enumerate(V[:i]):
                if near(x,a) and near(y,b):
                    v=c['off_diagonal'][k]
                    assert type(v) is int
                    A[i][j]+=v*(D//scale)
                    A[j][i]=A[i][j]
                    k+=1
        assert k==len(c['off_diagonal'])==196
        # Bareiss elimination on D*(M-J). Each pivot equals a leading
        # principal minor of this integer matrix. No pivoting is allowed.
        last=1
        minors=[]
        for i in range(49):
            pivot=A[i][i]
            assert pivot>0
            minors.append(pivot)
            for j in range(i+1,49):
                for h in range(i+1,49):
                    A[j][h],r=divmod(A[j][h]*pivot-A[j][i]*A[i][h],last)
                    assert r==0
            last=pivot
        e=lcm(43,d.denominator)
        assert cost**e < 7**(53*e//43)*t**int(e*d)*Q(999971,1000000)**e
        check_d=Q('0.155') if t<1 else Q('0.34')
        den=check_d.denominator
        assert (Q('3.3176673')**106*cost**33)**den < (Q('.999')*7**106)**den*t**(33*check_d.numerator)
        records.append(dict(t=str(t),integer_scale=D,positive_minors=len(minors),
                      determinant_sha256=sha256(str(last).encode()).hexdigest()))
    return dict(sha256=sha256(file.read_bytes()).hexdigest(),records=records,
                tail_factor="999971/1000000")

def code_replay():
    p=here.parent/'phase-patterns'/'seed367.json'
    C=json.loads(p.read_text())
    assert len(C)==367 and all(len(x)==5 and all(v in L for v in x) for x in C)
    assert all(any(not near(a,b) for a,b in zip(x,y)) for x,y in combinations(C,2))
    anchors=[[0]*5,C[0],C[-1]]
    replay=[]
    for z in anchors:
        counts=Counter(sum(winding(a,u,v) for a,u,v in zip(z,x,y)) for x in C for y in C)
        assert sum(counts.values())==len(C)**2
        for t,c in [(Q('0.97'),Q('10.952204')),(Q('1.02'),Q('11.078643'))]:
            assert sum(m*t**k for k,m in counts.items())<=c**5
        replay.append(dict(anchor=z,counts=dict(sorted(counts.items()))))
    return dict(sha256=sha256(p.read_bytes()).hexdigest(),ordered_pairs=len(C)**2,examples=replay)


def limitation():
    from math import comb
    # Expected count of short failing displacements from the causal-repair construction.
    z=Q(1,8)
    first=(1+2*z)**400*((3+4*z)/7)**660/z**177
    assert first<Q(993,1000)**20
    low=33*7*sum(comb(20,j)*6**j for j in range(10))/Q(7**20)
    assert low < Q(6,1000)
    # Moving from scale t to t+1, at most 2 for t and at most 3 per factor
    # of the falling factorial up to order nine.
    assert 2*3**9<7**20
    c=Q('0.90096886790242')
    assert 8*c**3-4*c*c-4*c+1>0 and c<Q('.901')
    assert 2*c*c-1<Q('.624') and 4*c**3-3*c<Q('.223')
    assert (1-2*sum(Q(v)**11 for v in ['.901','.624','.223']))/7>Q(1,20)
    assert Q(12,400)>Q(29,1000)
    # The two moment tests pass even when raw and check blocks depend on one another.
    for t,cost in [(Q('0.97'),Q('10.952204')),(Q('1.02'),Q('11.078643'))]:
        assert 7**106*((37+12*t*t)/49)**43 < cost**86
        assert 7**106*((37+12*t)/49)**33 < Q("3.317667")**106*cost**33
    return dict(first_moment_upper='993/1000',sparse_rows_upper='6/1000',
                cube_min_letter_mass_lower='1/20',cube_rooted_winding_lower='3/100',
                passes_both_moment_tests=True)

def anchored_cover():
    # Exhaust all seven-letter supports and roots. Detect wrapping triangles
    # and check the one-sided arc description used in the probability bound.
    cases=0
    for a in L:
        for subset in range(128):
            s=[i for i in L if subset>>i&1]
            good=all(not winding(a,x,y) for x in s for y in s)
            assert good==any(all(-k<=lift(x-a)<=3-k for x in s) for k in range(4))
            for x in s:
                for y in s:
                    if lift(x-a)>=0 and lift(y-a)<=0:
                        assert winding(a,x,y)==(lift(x-a)-lift(y-a)>=4)
            cases+=1
    return cases


if __name__=='__main__':
    print(json.dumps(dict(scalar=scalar(),two_inputs=causal_example(),lifts=test_lifts(),
                           matrices=matrix_certificates(),seed=code_replay(),
                           limitation=limitation(),anchored_cases=anchored_cover()),indent=2))
