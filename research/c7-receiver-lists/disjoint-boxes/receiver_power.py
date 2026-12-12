"""Exact replay for the two receiver inequalities and the obstruction.

Check the sign convention in the rotating blocks, drop only exact zero rows,
use the larger of the two one-letter frequency bounds when needed, and
separate normalized moments from raw counting measure. Check powers bracketing
the obstruction by integer comparisons. No floating point or numerical solver.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import importlib.util
import json

spec = importlib.util.spec_from_file_location('c7_moment', Path(__file__).with_name('receiver_moment.py'))
moment = importlib.util.module_from_spec(spec)
spec.loader.exec_module(moment)
Box, minors = moment.Box, moment.minors


def check_blocks(c):
    a = c*(1+c).reciprocal()
    p, kappa = 1-a, a.reciprocal()
    u, v, h = Q(261,10000), Q(10549,10000), Q(1,2)
    gain = [Q(1), Q(10297,10000), Q(8,5), Q(1)]
    table = [minors([[kappa-2*u, 0],[0, kappa-2*v]])]
    for j,x in enumerate([2*c*c-1, 3*c-4*c*c*c, -c], 1):
        lam = 1+x*c.reciprocal() if j != 3 else Box(0)
        if j != 3:
            w = lam*a
            assert 0 < w.lo < w.hi < [0,Q(802,1000),Q(357,1000)][j]
        s2 = 1-x*x
        f, g = p*s2, a*p
        off = -2*h*g*s2
        B = [[lam,0,0],[0,f*(lam-2*u*x),off],[0,off,g*(lam-2*v*x)]]
        z = [a+p*x,f,g*(x-1)]
        D = [[B[l][r]-gain[j]*lam*z[l]*z[r] for r in range(3)] for l in range(3)]
        if j == 3:
            assert all(e.lo == e.hi == 0 for e in D[0])
            D = [row[1:] for row in D[1:]]
        table.append(minors(D))
    assert sum(map(len,table)) == 10
    for j,w,cost in [(1,Q(802,1000),1),(2,Q(357,1000),1000)]:
        assert (2*cost*w)**3 < gain[j]**49
        assert 7*cost*w < gain[j]**59
    return dict(gains=list(map(str,gain)), leading_minors=table)


def one_letter():
    # h^2 = U + 1000 V. The third moment is bounded by 6 h^2 sqrt(V).
    assert 2*(1+Q(1,1000)) < Q(3,2)**2
    assert 24**2 < Q(4,5)**2*1000
    assert 6**2 < 4*2997*Q(1,2)
    assert Q(15,4) > Q(3,2)**2
    assert Q(23,4) > Q(4,5)*(Q(3,2)**3+Q(3,2))
    assert 2*Q(1,2)+9 <= 12 and 6*Q(1,2)+Q(1,2)**2 < 8
    assert (56*6)**2 <= 4*28*999*2
    costs = {4:Q(2), 6:Q(0), 8:Q(0)}
    for j in range(4,9):
        value = comb(8,j)*Q(3,2)**(j-2)
        if j%2:
            costs[j-1] += value/2
            costs[j+1] += value/2
        else:
            costs[j] += value
    for j,cost in costs.items():
        assert cost < comb(4,j//2)*7**(j//2)
    return {k:str(v) for k,v in costs.items()}


def power_interval(x, p):
    # Enclose x^p on a decimal grid by comparing exact integer powers.
    d = 10**10
    lo, hi = 0, 10*d
    def below(m):
        return m**p.denominator*x.denominator**p.numerator <= d**p.denominator*x.numerator**p.numerator
    assert below(lo) and not below(hi)
    while hi-lo > 1:
        m = (hi+lo)//2
        if below(m):
            lo = m
        else:
            hi = m
    return Q(lo,d), Q(hi,d)


def main():
    c = Box('0.90096886790241','0.90096886790242')
    poly = lambda x: 8*x**3-4*x**2-4*x+1
    assert Q(3,4) < c.lo < c.hi < 1 and poly(c.lo) < 0 < poly(c.hi)
    beta = (2*c).reciprocal()
    t = beta*(1-beta).reciprocal()
    below = sum(power_interval(x,Q(2631,1000))[1] for x in (beta.hi,t.hi))
    above = sum(power_interval(x,Q(2632,1000))[0] for x in (beta.lo,t.lo))
    assert below < 2 < above
    assert Q(49,52)+Q(3,52) == 1 and Q(49+4,52)+Q(51,52) == 2
    assert 59*4+1 == 237 and Q(3,237) == Q(1,79)
    assert 3+Q(5,237) == Q(716,237)
    print(json.dumps(dict(c=c.bounds(14), matrix=check_blocks(c), eighth_costs=one_letter(),
                          cubic_exponent='1/51', higher_order='716/237', higher_exponent='1/79',
                          at_3_631_upper=str(below), at_3_632_lower=str(above)),indent=2))


if __name__ == '__main__':
    main()
