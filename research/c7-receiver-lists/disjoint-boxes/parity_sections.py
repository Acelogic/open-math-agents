"""Exact primal and dual Lovasz certificates on five seven-cycle hyperplanes.

Replay with python3 -I parity_sections.py. All arithmetic after input is exact.
The search supplied only the five lists of frequency orbit representatives.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
import json

FIELD = range(7)
NEAR = (-1, 0, 1)
ZERO = (0, 0, 0)
ONE = (1, 0, 0)
# The real cubic field, in the basis 1, t, t^2 where t = 2 cos(2 pi/7).
COS2 = ((2,0,0),(0,1,0),(-2,0,1),(1,-1,-1),(1,-1,-1),(-2,0,1),(0,1,0))
KAPPA = (-1, 0, 2)
THETA = (-11, 4, 6)
LO, HI = F(1246979603717, 10**12), F(1246979603718, 10**12)
SUPPORT = {
    "123": ["003"],
    "1123": ["0220","0252","0316","0320"],
    "11123": ["00141","00306","01316","01353","01364","01400"],
    "11223": ["00163","01140","01146","02053","02130","02163","02164","03000","03026"],
    "111123": ["001423","001531","001630","002412","002514","002523","002524",
               "003401","013404","013532"],
}


def add(x,y):
    return tuple(a+b for a,b in zip(x,y,strict=True))


def scale(x,r):
    return tuple(v*r for v in x)


def mul(x,y):
    a,b,c = x
    i,j,k = y
    d = b*k+c*j-c*k
    return (a*i+d,a*j+b*i+c*k+2*d,a*k+b*j+c*i+2*c*k-d)


def power(x,k):
    out = ONE
    for _ in range(k):
        out = mul(out,x)
    return out


def inv(x):
    # Columns of multiplication by x. Cramer's rule for x*y=1.
    a,b,c = (mul(x,v) for v in [ONE,(0,1,0),(0,0,1)])
    row = a[0],b[0],c[0]
    co = (b[1]*c[2]-c[1]*b[2],c[1]*a[2]-a[1]*c[2],a[1]*b[2]-b[1]*a[2])
    v = scale(co,F(1,sum(u*w for u,w in zip(row,co))))
    assert mul(x,v) == ONE
    return v


def total(seq):
    out = ZERO
    for x in seq:
        out = add(out,x)
    return out


def bounds(x):
    ends = [(a*LO**i,a*HI**i) for i,a in enumerate(x)]
    return sum(min(z) for z in ends),sum(max(z) for z in ends)


def decimal(x):
    u = 10**8
    lo,hi = bounds(x)
    def fmt(z):
        assert z>0
        return f'{z//u}.{z%u:08d}'
    return [fmt(lo*u//1),fmt(-(-hi*u//1))]


def solve(A):
    # Solve A v = -1, again for the transpose when an upper certificate is needed.
    n = len(A)
    B = [list(row)+[scale(ONE,-1)] for row in A]
    for j in range(n):
        k = next(i for i in range(j,n) if B[i][j]!=ZERO)
        B[j],B[k] = B[k],B[j]
        iq = inv(B[j][j])
        B[j] = [mul(x,iq) for x in B[j]]
        for i in range(n):
            if i!=j and B[i][j]!=ZERO:
                r = scale(B[i][j],-1)
                B[i] = [add(x,mul(r,y)) for x,y in zip(B[i],B[j])]
    return [row[-1] for row in B]


def dot(d,t):
    return sum(i*j for i,j in zip(d,t,strict=True))%7


def average(orbit,t):
    return scale(total(COS2[dot(d,t)] for d in orbit),F(1,2*len(orbit)))


def check(key,support):
    s = tuple(map(int,key))
    n = len(s)
    freq = [tuple(map(int,q)) for q in support]
    assert all(len(q)==n and q[0]==0 and any(q) and set(q)<=set(FIELD) for q in freq)
    assert s[0]==1
    # Orbits under permutations of equal coefficients and global sign.
    groups = [[i for i,x in enumerate(s) if x==v] for v in (1,2,3)]
    def orbit(d):
        bins = [set(permutations([d[i] for i in group])) for group in groups]
        return {tuple(sign*x for x in sum(v,())) for v in product(*bins) for sign in (1,-1)}
    near = {d for d in product(NEAR,repeat=n) if any(d) and dot(d,s)==0}
    pending = near.copy()
    rows = []
    while pending:
        O = orbit(min(pending))
        assert O <= pending
        rows.append(O)
        pending -= O
    assert len(rows)==len(freq)
    A = [[average(O,t) for t in freq] for O in rows]
    mu = solve(A)
    assert all(bounds(w)[0]>0 for w in mu)
    # Fourier masses averaged over frequency orbits, including the trivial mass 1.
    freq_orbits = [orbit(t) for t in freq]
    for d in near:
        assert add(ONE,total(mul(v,average(O,d)) for v,O in zip(mu,freq_orbits)))==ZERO
    mass = add(ONE,total(mu))
    ordinary = scale(power(KAPPA,n),F(1,7))
    theta = scale(inv(mass),7**(n-1))
    ratio = mul(ordinary,inv(mass))
    up = None
    if key in ('11223','111123'):
        assert mass==ordinary and ratio==ONE
        assert theta==power(THETA,n)
    else:
        # Positive mass at zero, and assign w_j / |orbit_j| at every near difference.
        w = solve(list(zip(*A)))
        assert all(x==ZERO or bounds(x)[0]>0 for x in w)
        assert add(ONE,total(w))==mass
        assert bounds(add(mass,scale(ordinary,-1)))[0]>0
        M = 0
        # Unique representative for each character modulo the span of s.
        for suffix in product(FIELD,repeat=n-1):
            t = (0,)+suffix
            spec = add(ONE,total(mul(x,average(O,t)) for x,O in zip(w,rows) if x!=ZERO))
            assert spec==ZERO or bounds(spec)[0]>0
            M += int(spec!=ZERO)
        up = dict(positive_spectrum=M,zero_spectrum=7**(n-1)-M,
                  coefficients={str(min(O)):list(map(str,x)) for O,x in zip(rows,w) if x!=ZERO})
    return dict(near_differences=len(near),order=7**(n-1),theta_exact=list(map(str,theta)),
                theta_interval=decimal(theta),relative_to_full=decimal(ratio),
                dual_masses={t:list(map(str,x)) for t,x in zip(support,mu)},
                upper_certificate=up)


def main():
    poly = lambda t:t**3+t**2-2*t-1
    assert 1<LO<HI<2 and poly(LO)<0<poly(HI)
    assert mul(KAPPA,THETA)==(7,0,0)
    assert all(mul(COS2[1],COS2[i])==add(COS2[(i-1)%7],COS2[(i+1)%7]) for i in FIELD)
    assert mul(THETA,add((2,0,0),scale(COS2[3],-1)))==scale(COS2[3],-7)
    out = {key:check(key,reps) for key,reps in SUPPORT.items()}
    assert F(out['11123']['theta_interval'][1])<395
    print(json.dumps(out,indent=2))


if __name__=='__main__':
    main()
