"""Replay the C7 reconstruction, centered-word cancellation and numeric separation.

Run with python3 -I seven_point_barrier.py. Only exact integer and rational
operations are used. No rank thresholds, floating point or optimizer.
"""
from fractions import Fraction as F
from itertools import product
import json


# Q[z]/(1+z+...+z^6). Strip the last coefficient after cyclic multiplication.
def reduce7(coeff):
    return tuple(u - coeff[6] for u in coeff)


def z(k):
    return reduce7(tuple(F(i == k % 7) for i in range(7)))


def plus(*xs):
    return reduce7(tuple(map(sum, zip(*xs))))


def scale(a, x):
    return tuple(a * b for b in x)


def mul(a, b):
    return reduce7(tuple(sum(a[i] * b[(j-i) % 7] for i in range(7)) for j in range(7)))


def harmonics():
    unit = z(0)
    zero = scale(0, unit)
    c = scale(F(-1, 2), plus(z(3), z(4)))
    inv = plus(scale(-8, mul(c, c)), scale(4, c), scale(4, unit))
    assert mul(c, inv) == unit
    kappa = plus(unit, inv)
    outer = scale(F(1, 2), plus(scale(7, unit), scale(-5, kappa)))
    def sample(i):
        return outer if i % 7 in (3, 4) else kappa
    for shift, m in product(range(7), (-1, 0, 1)):
        lhs = plus(*(mul(sample(j-shift), z(m*j)) for j in range(7)))
        assert lhs == scale(7, z(m*shift))
    # Keep order in every word. A stands for the constant term, and the
    # two nonconstant symbols may be noncommuting adjoints.
    surviving = {}
    for n in (1, 2, 3):
        words = []
        for w in product((-1, 0, 1), repeat=n):
            coeff = plus(*(z(j*sum(w)) for j in range(7)))
            assert coeff == (scale(7, unit) if sum(w) == 0 else zero)
            if coeff != zero:
                words.append(''.join('A+-'[i] for i in w))
        surviving[n] = sorted(words)
    assert surviving[3] == sorted(['AAA','A+-','A-+','+A-','-A+','+-A','-+A'])
    return {'rotated_mode_identities': 21, 'ordered_words_checked': 39,
            'surviving_words': surviving, 'centered_cubic_words_surviving': 0}


def translate(n):
    # The change (x,u) -> (u,u-x) turns the translated matrix into copies
    # of the original. Check on arbitrary formal entries, with no symmetry.
    vertices = list(product(range(7), repeat=n))
    def sub(u, x):
        return tuple((a-b) % 7 for a,b in zip(u,x))
    rows = {(x,u): (u,sub(u,x)) for x,u in product(vertices, repeat=2)}
    assert len(set(rows.values())) == len(vertices)**2
    count = 0
    for x,u in rows:
        for y in vertices:
            # Every nonzero sits in the unique position v = u + y - x.
            v = tuple((a+b-c) % 7 for a,b,c in zip(u,y,x))
            assert rows[x,u][1] == rows[y,v][1] and sub(v,u) == sub(y,x)
            assert (x == y) == (u == v)
            count += 1
    return {'length': n, 'translated_rows': len(rows), 'entry_positions': count}


def constants():
    # cos(pi/7) satisfies 8x^3-4x^2-4x+1 = 0. The cubic is increasing
    # above 3/4 and has opposite signs at these two rational endpoints.
    cubic = lambda x: 8*x**3-4*x**2-4*x+1
    lo, hi = F('0.90096886790241'), F('0.90096886790242')
    assert cubic(lo) < 0 < cubic(hi)
    theta = [F('3.3176672073'), F('3.3176672075')]
    assert theta[0] < 7*lo/(1+lo) < 7*hi/(1+hi) < theta[1]
    a = F(473,1000)
    coarse = 1 - F(9,20)**2/2
    assert a < coarse/(1+coarse) < lo/(1+lo)
    t0 = F(23,50)
    small = 7*a*a/t0
    middle = 7*t0*(1+F(4,3)*(1-t0)*(1-2*t0))
    large = F(7,2)
    assert F(4,3)*(2-3*t0) < 1
    assert F(4,3)*F(1,2)*2*F(3,2) == 2
    assert 1-2*F(4,3)*t0*(1-t0) > 0
    assert theta[1] < F(17,5) < min(small, middle, large)
    return {'theta_interval': ['3.3176672073','3.3176672075'],
            'mean_cutoff': str(t0), 'peak_lower_bound': str(a),
            'three_lower_bounds': list(map(str, (small, middle, large))),
            'li_certificate_floor': '17/5'}


if __name__ == '__main__':
    print(json.dumps({'harmonics': harmonics(), 'translation': [translate(1), translate(2)],
                      'constants': constants()}, indent=2))
