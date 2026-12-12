"""Check the seven-cycle receiver-moment dilation by rational interval arithmetic."""
from fractions import Fraction as Q
from itertools import permutations, product
from pathlib import Path
from collections import Counter
import json


class Box:
    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = Q(hi) if hi is not None else self.lo
        assert self.lo <= self.hi

    def __add__(self, other):
        other = box(other)
        return Box(self.lo+other.lo, self.hi+other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self+(-box(other))

    def __rsub__(self, other):
        return other+(-self)

    def __mul__(self, other):
        other = box(other)
        v = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Box(min(v), max(v))

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.lo > 0
        return Box(1/self.hi, 1/self.lo)

    def bounds(self, places=12):
        n = 10**places
        def decimal(t):
            assert t >= 0
            return f'{t//n}.{t%n:0{places}d}'
        return [decimal(self.lo*n//1), decimal(-(-self.hi*n//1))]


def box(x):
    return x if isinstance(x, Box) else Box(x)


def minors(M):
    answer = []
    for size in range(1, len(M)+1):
        det = Box(0)
        for p in permutations(range(size)):
            inversions = sum(p[i] > p[j] for i in range(size) for j in range(i+1, size))
            term = Box((-1)**inversions)
            for i, j in enumerate(p):
                term = term*M[i][j]
            det += term
        assert det.lo > 0
        answer.append(det.bounds())
    return answer


def spectral_blocks(c):
    a = c*(1+c).reciprocal()
    beta = (2*c).reciprocal()
    u, v, h = Q(1,40), Q(1), Q(93,200)
    powers = [1, Q(257,250), Q(8,5), 1]
    out = {}
    for q, x in enumerate((Box(1), 2*c*c-1, 3*c-4*c*c*c, -c)):
        # cos(4 pi/7) = -cos(3 pi/7) = 3c - 4c^3.
        lam = 1+2*beta*x
        if q == 0:
            # The constant row and column vanish identically.
            out[q] = minors([[lam-2*u, 0], [0, lam-2*v]])
            continue
        if q == 3:
            # 1+2 beta (-c) is exactly zero.
            lam = Box(0)
        assert -1 < x.lo <= x.hi < 1
        f = (1-a)*(1-x*x)
        g = a*(1-a)
        off = -2*h*g*(1-x*x)
        scaled = [[lam,0,0], [0,f*(lam-2*u*x),off], [0,off,g*(lam-2*v*x)]]
        z = [a+(1-a)*x, f, g*(x-1)]
        M = [[scaled[i][j]-powers[q]*lam*z[i]*z[j] for j in range(3)] for i in range(3)]
        if q == 3:
            assert all(e.lo == e.hi == 0 for e in M[0])
            M = [row[1:] for row in M[1:]]
        out[q] = minors(M)
    return dict(gains=[str(x) for x in powers], leading_minors=out)


def moment_data(code, beta):
    n = len(code[0])
    assert len(set(map(tuple,code))) == len(code)
    assert all(len(x) == n and all(0 <= a < 7 for a in x) for x in code)
    counts = {}
    for x in code:
        for z in product((-1,0,1), repeat=n):
            y = tuple((u+t)%7 for u,t in zip(x,z))
            counts.setdefault(y,[0]*(n+1))[sum(t != 0 for t in z)] += 1
    assert all(sum(counts[tuple(x)]) == 1 for x in code)
    bins = Counter(map(tuple,counts.values()))
    powers = [Box(1)]
    for i in range(n):
        powers.append(powers[-1]*beta)
    loads = [(k,sum(p*r for p,r in zip(powers,profile))) for profile,k in bins.items()]
    mass = Box(len(code))
    for _ in range(n):
        mass = mass*(1+2*beta)
    moments = {}
    for j in (3,4,5):
        value = Box(sum(k*x.lo**j for k,x in loads), sum(k*x.hi**j for k,x in loads))*mass.reciprocal()
        assert value.hi < 1 if j <= 4 or n == 5 else value.lo > 1
        moments[j] = value.bounds()
    return dict(length=n, size=len(code), normalized_moments=moments)


def fourth_two(beta):
    # Translate one word to zero. Include every subset, even nonmaximal codes.
    scale = 10**6
    low, high = 554958, 554959
    assert Q(low,scale) < beta.lo < beta.hi < Q(high,scale)
    words = list(product(range(7),repeat=2))
    weights = [scale,high,0,0,0,0,high]
    rows = [[weights[x-u]*weights[y-v] for u,v in words] for x,y in words]
    counts = Counter()
    best = Q(0)
    witness = None
    def visit(code, remaining, loads):
        nonlocal best, witness
        counts[len(code)] += 1
        numerator = sum(x**4 for x in loads)
        denominator = len(code)*(scale+2*low)**2 * scale**6
        if numerator*best.denominator > denominator*best.numerator:
            best = Q(numerator,denominator)
            witness = [words[i] for i in code]
        while remaining:
            j = remaining.pop()
            row = rows[j]
            visit(code+[j], [i for i in remaining if not row[i]],
                  [x+y for x,y in zip(loads,row)])
    visit([0], [i for i,k in enumerate(rows[0]) if not k], rows[0])
    assert sum(counts.values()) == 242972 and best < Q('0.96717')
    return dict(codes_by_size=dict(sorted(counts.items())),
                total=sum(counts.values()), maximum_of_upper_estimates=Box(best).bounds(),
                example=witness)


def main():
    c = Box('0.90096886790241','0.90096886790242')
    poly = lambda t: 8*t**3-4*t**2-4*t+1
    assert Q(3,4)<c.lo<c.hi<1 and poly(c.lo)<0<poly(c.hi)
    beta = (2*c).reciprocal()
    assert (1-beta-beta*beta).lo > 0 and (2-6*beta*beta).lo > 0
    seeds = Path(__file__).resolve().parent.parent/'phase-patterns'
    results = {'c':c.bounds(14),'dilation':spectral_blocks(c),
               'two_sites':fourth_two(beta),
               'one_site':moment_data([[0],[2],[4]], beta),
               'seeds':{p:moment_data(json.loads((seeds/p).read_text()),beta)
                        for p in ('seed367.json','seed367-distant.json')}}
    print(json.dumps(results,indent=2))


if __name__ == '__main__':
    main()
