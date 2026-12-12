"""Replay the all-length weighted triple estimate using integer matrices.

Only the standard library is needed. The certificate was found by a numerical
search. None of the search output is trusted by this verifier.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha256
import json

HERE = Path(__file__).resolve().parent
SITES = range(7)


def weight(x,y,z):
    diffs = {(i-j)%7 for i,j in product((x,y,z), repeat=2)}
    if 3 in diffs:
        return 0
    if 2 in diffs:
        return 4 if len({x,y,z}) == 3 else 2
    return 11 if 1 in diffs else 18


def positive_definite(mat):
    """Sylvester's criterion via fraction-free symmetric elimination."""
    n = len(mat)
    assert n and all(len(row)==n for row in mat)
    assert all(type(mat[i][j]) is int and mat[i][j]==mat[j][i]
               for i,j in product(range(n),repeat=2))
    m=[row[:] for row in mat]
    leading=[]
    prev=1
    for i in range(n):
        p=m[i][i]
        assert p>0, (n, i, p)
        leading.append(p)
        for j in range(i+1,n):
            for k in range(j,n):
                q,r=divmod(m[j][k]*p-m[i][j]*m[i][k],prev)
                assert r==0
                m[j][k]=m[k][j]=q
        prev=p
    return {'positive_leading_minors':len(leading),
            'minor_list_sha256':sha256(str(leading).encode()).hexdigest(),
            'determinant':str(leading[-1])}


def entry(data,u,v):
    # The extra input family has label -1. All indices after that are
    # in global cyclic coordinates. A uses the earlier anchor as origin.
    i,x=u
    j,y=v
    if i==j==-1:
        if x==y:
            return data['diagonal']
        return data['adjacent'] if (x-y)%7 in (1,6) else 0
    if i==j or i==-1 or j==-1:
        a=max(i,j)
        return data['P'][(x-a)%7][(y-a)%7]
    if (j-i)%7==1:
        return data['A'][(x-i)%7][(y-i)%7]
    if (i-j)%7==1:
        return data['A'][(y-j)%7][(x-j)%7]
    return 0



def icbrt(n):
    """Floor of the real cube root on nonnegative integers."""
    assert n>=0
    l,r=0,1
    while r**3<=n:
        r*=2
    while r-l>1:
        m=(l+r)//2
        if m**3<=n:
            l=m
        else:
            r=m
    assert l**3<=n<(l+1)**3
    return l


def check_dual(file):
    raw=file.read_bytes()
    data=json.loads(raw)
    R,B,Fblocks,C=[data[key] for key in ('R','B','F','C')]
    assert len(Fblocks)==7
    for mat in [R,B,C,*Fblocks]:
        assert len(mat)==7 and all(len(row)==7 and all(type(z) is int for z in row)
                                   for row in mat)
    def dual_entry(u,v):
        i,x=u
        j,y=v
        if i==j==-1:
            return R[x][y]
        if i==-1:
            return B[(x-j)%7][(y-j)%7]
        if j==-1:
            return B[(y-i)%7][(x-i)%7]
        return Fblocks[(j-i)%7][(x-i)%7][(y-i)%7]
    indices=list(product(range(-1,7),SITES))
    S=[[dual_entry(u,v) for v in indices] for u in indices]
    cert={'dual_gram':positive_definite(S)}
    for x,y in product(SITES,repeat=2):
        assert C[x][y]==C[y][x] and C[x][y]>=0
        assert R[x][y]==R[(x+1)%7][(y+1)%7]
        assert R[x][x]==R[0][0] and R[x][(x+1)%7]==0
        assert Fblocks[1][x][y]==Fblocks[6][x][y]==0
    # In the dual Gram, (U+V_i)^T(U+V_i) = R - T_i.
    T=[[-B[x][y]-B[y][x]-Fblocks[0][x][y] for y in SITES] for x in SITES]
    for sign in (1,-1):
        cert['T+C' if sign>0 else 'T-C']=positive_definite(
            [[T[x][y]+sign*C[x][y] for y in SITES] for x in SITES])
    num=0
    for x,y in product(SITES,repeat=2):
        # Rotate (x,0,y) to (0,y,x) and (y,x,0), then recenter.
        u=C[x][y]*C[-y%7][(x-y)%7]*C[(y-x)%7][-x%7]
        num+=weight(x,0,y)*icbrt(u)
    denom=R[0][0]
    ratio=F(num,denom)
    c=F('0.90096886790241')
    assert F('89.5776')<ratio*7*c/(1+c)
    return {'dual_sha256':sha256(raw).hexdigest(),'positive_definiteness':cert,
            'lower_numerator':num, 'lower_denominator':denom,
            'per_word_lower':str(ratio),'method_lower_times_theta':str(ratio*7*c/(1+c))}


def verify(file):
    raw=file.read_bytes()
    data=json.loads(raw)
    h=data['denominator']
    assert type(h) is int and h>0
    for key in ('A','P','H'):
        m=data[key]
        assert len(m)==7 and all(len(r)==7 and all(type(v) is int for v in r) for r in m)
    P,H=data['P'],data['H']
    def middle(a,b,c):
        return H[(a-b)%7][(c-b)%7]
    for i,x,y in product(SITES,repeat=3):
        assert middle(x,i,y)>=0
        product_bound=middle(x,i,y)*middle(i,y,x)*middle(y,x,i)
        assert product_bound >= (h*weight(x,i,y))**3
    indices=list(product(range(-1,7),SITES))
    gram=[[entry(data,u,v) for v in indices] for u in indices]
    cert={'gram': positive_definite(gram)}
    for sign in (1,-1):
        cert['P+H' if sign>0 else 'P-H']=positive_definite(
            [[P[i][j]+sign*H[i][j] for j in SITES] for i in SITES])
    c_lo,c_hi=F('0.90096886790241'),F('0.90096886790242')
    cubic=lambda x:8*x**3-4*x**2-4*x+1
    assert cubic(c_lo)<0<cubic(c_hi)
    # The derivative is positive for x >= 3/4. The cosine lies there.
    t_lo=7*c_lo/(1+c_lo)
    t_hi=7*c_hi/(1+c_hi)
    D=F(data['diagonal'],h)
    assert F('89.43') < F(120,49)*t_lo**3 < F(120,49)*t_hi**3 < D*t_lo
    upper=F('89.578')
    assert D*t_hi<upper
    return {'certificate_sha256':sha256(raw).hexdigest(),'positive_definiteness':cert,
            'entrywise_inequalities':343,'per_word_factor':str(D),
            'total_upper':str(upper),'still_above_threshold':True}


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    primary=verify(HERE/'shared-triple-gram-certificate.json')
    dual=check_dual(HERE/'shared-triple-gram-dual.json')
    assert F(dual['per_word_lower']) <= F(primary['per_word_factor'])
    print(json.dumps({'upper':primary,'method_limit':dual},indent=2))
