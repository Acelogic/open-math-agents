"""Exact end-to-end replays for TENSOR-CUTS.md.

Possible failures include reversing the complement graph, reading all
differences in the same coordinate, using the diagonal label as side
information, centering the wrong set, mixing 2 with the numerator modulus,
silently rounding a huge divisible term, omitting a wraparound edge, or
underestimating the rank of the actual transmitted matrix.
"""
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

if not __debug__:
    raise SystemExit("Keep assertions enabled")


def distances(x, y):
    return {min((a-b) % 7, (b-a) % 7) for a, b in zip(x, y, strict=True)} - {0}


def table_six():
    # Tomar, section 9.3. In the original labels the separating steps are ±3.
    representatives = "00000 00103 00310 03001 03215".split()
    g = (3, 2, 2, 1, 1)
    words = [tuple((int(a)+k*b) % 7 for a, b in zip(r, g, strict=True))
             for r in representatives for k in range(7)]
    assert len(set(words)) == 35
    assert all(3 in distances(x,y) for x,y in combinations(words,2))
    # Since 5*3 = 1 mod 7, the distinguishing steps in the complement become ±1.
    standard = [tuple(5*a % 7 for a in x) for x in words]
    pair_types = Counter("".join(map(str, sorted(distances(x, y))))
                         for x, y in combinations(standard, 2))
    assert sum(pair_types.values()) == comb(35, 2)
    assert all("1" in t and ("2" in t or "3" in t) for t in pair_types)
    assert 2**5 < 35 < 3**5
    return dict(words=len(words), pairs=comb(35, 2), step_sets=pair_types,
                opposite_graph_failures=0, original_graph_failures=0,
                pairwise_near_word_limit=2**5)


def rank(a):
    rows = [list(map(Q, row)) for row in a]
    r = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        for i in range(r+1, len(rows)):
            factor = rows[i][j] / rows[r][j]
            if factor:
                rows[i] = [t-factor*u for t, u in zip(rows[i], rows[r], strict=True)]
        r += 1
    return r


def decoder(den, diagonal, drift, multiplier):
    indices = list(product(range(7), range(2)))
    n = len(indices)
    edge = [(x+a) % 7 for x, a in indices]
    known = [[j for j,(y,_) in enumerate(indices) if (x-y) % 7 in (1,6)] for x,_ in indices]
    unknown = [[j for j in range(n) if j not in k] for k in known]
    assert all(i in u and len(u) == 10 for i,u in enumerate(unknown))
    mod = 2 * den
    # This term must vanish on reduction, including after amplification.
    def divisible(e, f):
        return mod * (-1)**(e+f) * (10**90 + 11*e + 7*f)
    kernel = [[diagonal*(e == f) + drift + divisible(e, f)
               for f in range(7)] for e in range(7)]
    mat = [[kernel[e][f] for f in edge] for e in edge]
    assert rank(mat) == rank(kernel) == 7
    error = []
    for i,u in enumerate(unknown):
        for j in u:
            assert (edge[i] == edge[j]) == (i == j)
            err = den*(i == j) - mat[i][j] + divisible(edge[i],edge[j])
            assert err == (den-diagonal)*(i == j) - drift
            error.append(Q(err,den)**2)
    relative = sum(error) / n
    scale = multiplier**2
    assert scale*diagonal == den
    factor = [[scale*t % mod for t in row] for row in kernel]
    mistakes = [0]*n
    squares = [0]*n
    for x in product(range(2), repeat=n):
        # Compute from seven shared edge sums only, then decode using known bits.
        counts = [0]*7
        for j,bit in enumerate(x):
            counts[edge[j]] += bit
        signal = [sum(a*b for a,b in zip(row,counts,strict=True)) % mod for row in factor]
        for i,u in enumerate(unknown):
            e = edge[i]
            side = sum(factor[e][edge[j]]*x[j] for j in known[i])
            residual = (signal[e] - side - scale*drift*len(u)//2) % mod
            signed = scale*drift * sum(2*x[j]-1 for j in u)
            assert (2*residual - 2*den*x[i] - signed) % (2*mod) == 0
            decoded = int(den < 2*residual < 3*den)
            wrong = int(decoded != x[i])
            assert wrong * den**2 <= signed**2
            mistakes[i] += wrong
            squares[i] += signed**2
    inputs = 2**n
    for i,u in enumerate(unknown):
        assert squares[i] == inputs*len(u)*(scale*drift)**2
        assert mistakes[i]*den**2 <= squares[i]
    assert not any(mistakes) if drift == 0 else all(mistakes)
    return dict(denominator=den, diagonal_signal=str(Q(diagonal, den)),
                drift=str(Q(drift, den)), multiplier_per_side=multiplier,
                rank=7, bits=14, input_vectors=inputs, decisions=n*inputs,
                relative_squared_error=str(relative), mistakes=sum(mistakes),
                worst_bit_error=str(Q(max(mistakes),inputs)),
                after_scaling_second_moment=str(Q(max(squares),inputs*den**2)))


if __name__ == "__main__":
    results = [decoder(1,1,0,1), decoder(8,8,1,1), decoder(256,1,0,16)]
    print(json.dumps(dict(table_six=table_six(), matrices=results,
                          total_decisions=sum(r["decisions"] for r in results)),
                     indent=2, sort_keys=True))
