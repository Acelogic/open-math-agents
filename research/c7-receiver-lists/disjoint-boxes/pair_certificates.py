"""Certify the recursive, translation-invariant C7 pair relaxation.

Failure modes include confusing a pseudo-distribution with a code, using
the wrong real root of the cubic, rounding a vanishing Fourier mode,
dropping the sign multiplicity or the edge between distances 3 and 3,
skipping a projection, and extending a finite check without the induction
inequalities. No numerical optimizer or third-party package is needed.
Run from the directory containing pair-seeds.json, with assertions enabled.
"""

from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from pathlib import Path
import json
import math


def isolate():
    """For a = 2 cos(pi/7) - 1, see PairSeed.cubic and PairSeed.a_bounds."""
    def poly(x):
        return x**3 + 2*x**2 - x - 1
    l, h = Q(8019377,10**7), Q(8019378,10**7)
    assert poly(l) < 0 < poly(h) and 4*l > 1
    for _ in range(180):
        m = (l+h)/2
        if poly(m) < 0:
            l = m
        else:
            h = m
    assert poly(l) < 0 < poly(h)
    return l,h


LOW, HIGH = isolate()


class E:
    """(x + y a + z a^2) / d in the real cubic field."""
    __slots__ = ("coef",)

    def __init__(self,x=0,y=0,z=0,d=1):
        assert all(type(t) is int for t in (x,y,z,d)) and d
        g = math.gcd(x,y,z,d) * (1 if d > 0 else -1)
        self.coef = x//g,y//g,z//g,d//g

    def __neg__(self):
        x,y,z,d = self.coef
        return E(-x,-y,-z,d)

    def __add__(self,b):
        x,y,z,d = self.coef
        if type(b) is int:
            return E(x+b*d,y,z,d)
        u,v,w,e = b.coef
        return E(x*e+d*u,y*e+d*v,z*e+d*w,d*e)

    __radd__ = __add__

    def __sub__(self,b):
        return self + (-b)

    def __rsub__(self,b):
        return -self + b

    def __mul__(self,b):
        x,y,z,d = self.coef
        if type(b) is int:
            return E(b*x,b*y,b*z,d)
        u,v,w,e = b.coef
        c3 = y*w+z*v
        c4 = z*w
        # a^3 = 1+a-2a^2 and a^4 = -2-a+5a^2
        return E(x*u+c3-2*c4,x*v+y*u+c3-c4,x*w+y*v+z*u-2*c3+5*c4,d*e)

    __rmul__ = __mul__

    def __pow__(self,n):
        assert type(n) is int and n>=0
        if n==0:
            return E(1)
        t = self**(n//2)
        return t*t if n%2==0 else t*t*self

    def sign(self):
        x,y,z,d = self.coef
        if x==y==z==0:
            return 0
        lo = x + y*(LOW if y>0 else HIGH) + z*(LOW if z>0 else HIGH)**2
        hi = x + y*(HIGH if y>0 else LOW) + z*(HIGH if z>0 else LOW)**2
        assert 0<lo<=hi or lo<=hi<0, ("unresolved sign",self.coef)
        return 1 if 0<lo else -1


A = E(0,1)
T = 3+2*A-2*A**2
P = E(2,0,0,7)*T
R = E(1,0,0,2)*(T-1)
C1 = A*A+2*A-1
C2 = C1*C1-2
C3 = -1-A
COS = (E(2),C1,C2,C3,C3,C2,C1)
FOURIER = tuple((E(1),) + tuple(COS[i*j%7] for j in range(1,4)) for i in range(4))
BOX = ((1,1,0,0),(0,1,1,0),(0,0,1,1),(0,0,0,2),(1,2,2,2))


@cache
def types(n,k):
    if k==1:
        return [(n,)]
    return [(i,)+v for i in range(n+1) for v in types(n-i,k-1)]


@cache
def linear(row, alphabet):
    """Coefficients of prod_i (sum_j alphabet[i,j] * X_j)^row[i]."""
    if not any(row):
        return {(0,0,0,0): 1}
    i = next(i for i,v in enumerate(row) if v)
    prev = row[:i]+(row[i]-1,)+row[i+1:]
    out = {}
    for v,a in linear(prev,alphabet).items():
        for j,c in enumerate(alphabet[i]):
            if type(c) is int and c==0:
                continue
            w = v[:j]+(v[j]+1,)+v[j+1:]
            out[w] = out.get(w,0)+a*c
    return out


def dot(row,x):
    return sum((c*x[v] for v,c in row.items() if v in x),E())


def floor_t(d):
    l,h = 0,4**d+1
    while l+1<h:
        m = (l+h)//2
        if (T**d-m).sign() >= 0:
            l=m
        else:
            h=m
    assert (T**d-l).sign()>=0 and (T**d-(l+1)).sign()<0
    return l


def cap(d,strong):
    if strong and d==4:
        return 115
    return [1,3,10,33 if strong else 35][d] if d<=3 else floor_t(d)


def certify(n,raw,strong):
    tab = types(n,4)
    assert len(raw)==len(tab)
    x = {v:E(*q) for v,q in zip(tab,raw)}
    origin = (n,0,0,0)
    assert (x[origin]-1).sign()==0
    for v,t in x.items():
        assert t.sign()>=0
        if v!=origin and not v[2]+v[3]:
            assert t.sign()==0
    ft = {v:dot(linear(v,FOURIER),x) for v in tab}
    assert all(t.sign()>=0 for t in ft.values())
    obj = (E(0),E(3),E(21,0,0,2),E(35))[n] if n<=3 else T**n
    if strong and n==4:
        obj=E(231,0,0,2)
    assert (ft[origin]-obj).sign()==0
    if n>=4 and not (strong and n==4):
        assert all(ft[v].sign()==0 for v in tab if v[3]==0 and v!=origin)
    counts = [0]*n
    for v in types(n,5):
        d = v[-1]
        if d==n:
            continue
        assert (cap(d,strong)-dot(linear(v,BOX),x)).sign()>=0, (n,v)
        counts[d]+=1
    assert counts==[math.comb(n-d+3,3) for d in range(n)]
    return dict(length=n,objective_cubic=obj.coef,frequencies=len(ft),
                zero_modes=sum(t.sign()==0 for t in ft.values()),cylinders_by_free=counts)
L,H = Q(3317667,10**6),Q(3317668,10**6)
p,r,k = 2*H/7,(H-1)/2,1-1/H


def w(d):
    return (Q(1),Q(9,10),Q(9,10),Q(9,10),Q(94,100))[d] if d<5 else Q(997,1000)


@cache
def upper(g,h,d):
    """Upper bound for mass / T^d. g edges contain zero, h do not."""
    s = g+h
    if not s:
        return Q(1)
    a = g*upper(g-1,h,d) if g else Q()
    b = h*r*p**(s-1)
    c = d*(upper(g,h,d-1)/L+k*p**s) if d else Q()
    return (a+b+c)/(s+d)


def induction():
    assert (T*10**6-3317667).sign()>0 and (T*10**6-3317668).sign()<0
    assert 0<p<1 and 0<k<1
    assert all(w(d)*H**d <= cap(d,True) for d in range(5))
    assert (1-w(5))*L**5>=1
    ratios = [max(upper(8-d-h,h,d) for h in range(9-d)) for d in range(8)]
    assert all(b<=w(d) for d,b in enumerate(ratios))
    # s>=7. Separate bounds for fixed letters and free letters.
    assert r*p**6 < Q(9,10) and 1/L+k*p**7 < Q(9,10)
    checks = 0
    for s in range(1,7):
        # For d>=6 both w(d) and w(d-1) have stabilized. The slack
        # is then affine with nonnegative slope in d.
        for d in range(9-s,max(9-s,6)+1):
            fixed = max(Q(1) if s==1 else w(d),r*p**(s-1))
            free = w(d-1)/L+k*p**s
            assert s*fixed+d*free <= (s+d)*w(d), (s,d)
            if d>=6:
                assert free<w(d)
            checks+=1
    assert H**20*p**7 < 367**4
    return dict(base=8,base_ratios_upper=[str(b) for b in ratios],
                finite_steps=checks,large_s_from=7,constant_w_from=5,
                projection_rate_comparison="theta^20 p^7 < 367^4")



def five_lower(d):
    return 367**(d//5)*[1,3,10,30,100][d%5]


def deep():
    # Every distinct pair of the archived five-letter code must differ by
    # at least two (cyclically) in one coordinate. Leading zeroes matter.
    data = Path(__file__).with_name("pair-five.txt").read_bytes()
    enc = [int(k) for k in data.split()]
    assert len(enc)==367 and all(0<=v<7**5 for v in enc)
    words = [[v//(7**i)%7 for i in range(4,-1,-1)] for v in enc]
    checks = 0
    for i,x in enumerate(words):
        for y in words[:i]:
            assert any(2<=(a-b)%7<=5 for a,b in zip(x,y))
            checks+=1

    # For d<=10, start at n=24 and induct on n. A good fixed edge
    # contributes at most the previous cap. Bound the other two cases here.
    for d in range(11):
        s = 24-d
        masses = [upper(s-h,h,d)*H**d for h in range(s+1)]
        assert max(masses)<=five_lower(d)
        assert r*H**d*p**s<=five_lower(d)
        if d:
            assert five_lower(d-1)+(H-1)*H**(d-1)*p**(s+1)<=five_lower(d)

    # For d>=11, B(s,d) suffices. If n>=1440 and d<720, min(s,d)=d.
    # Otherwise 27d<=20n implies 20 min(s,d)>=7d.
    assert r < Q(29,25)
    for j in range(5):
        assert five_lower(j)**5 >= Q(4,5)**5 * 367**j
    for e,d,c in [(20,11,Q(1,2)),(7,720,Q(9895,10000))]:
        assert H**20*p**e < 367**4*c
        assert c<1 and Q(29,20)**20*c**d < 1
    return dict(word_file_sha256=sha256(data).hexdigest(),distinct_pairs=checks,
                length_from=1440,smaller_lengths="27d <= 20n",
                small_d_base=24,split_points=[11,720])



def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    data = Path(__file__).with_name("pair-seeds.json").read_bytes()
    seeds = json.loads(data)
    assert set(seeds)=={str(n) for n in range(1,8)}|{"4s"}
    assert (A**3+2*A**2-A-1).sign()==0
    assert (COS[1]+COS[2]+COS[3]+1).sign()==0
    assert (T*(3+A)-7*(A+1)).sign()==0
    results = [certify(n,seeds[str(n)],n>=5) for n in range(1,8)]
    results.insert(4,certify(4,seeds["4s"],True))
    print(json.dumps(dict(
        status="C7 pair relaxation only, not a code",
        seed_sha256=sha256(data).hexdigest(),arithmetic="Q[a]/(a^3+2a^2-a-1)",
        seeds=results,tail=induction(),deep=deep()),indent=2))


if __name__=="__main__":
    main()
