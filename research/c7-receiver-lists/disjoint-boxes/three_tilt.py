"""Exact numeric checks for the short signed-polynomial construction.

Risks include confusing near with zero, an inverted Fourier convention,
interchanging the two truncations, ignoring the negative part in the
operator estimate, or rounding the matrix comparison or the tiny
exponential margin. Work with rational enclosures, a rational matrix
and an explicit perturbation budget. The analytic argument in
THREE-INTEGERS.md and the separate Lean theorems have distinct scopes.
"""

from fractions import Fraction as F
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location
import json

HERE = Path(__file__).resolve().parent
A = F("0.8019377")
B = 1 - A**2
P = F("3.317667") / 7
ERR = F("0.0000001")
L = [F(x) for x in ("1", "0", "-.408", "-.092")]
J = [F(x) for x in ("0", "1", ".037", ".411")]


def lookup(x, n):
    i = n % 7
    return x[min(i, 7 - i)]


def positive(X):
    pivots = []
    for i, row in enumerate(X):
        pivot = row[i]
        assert pivot > 0
        pivots.append(pivot)
        for j in range(i + 1, len(X)):
            r = X[j][i] / pivot
            for k in range(i + 1, len(X)):
                X[j][k] -= r * row[k]
    return [int(a * 10**9) for a in pivots]


def tilt():
    # A is the lower endpoint for a and P the lower endpoint for p.
    # The row-sum perturbation is bounded before squaring.
    U = P + F("0.000001") / 7
    a = A + ERR
    b = 1 - a**2
    assert U - P < 2 * ERR and a - A == ERR and B - b < 2 * ERR
    assert 7 * 4 * ERR < F("0.000003")
    assert F("1.01") * F(".000003") * (2 + F(".000003")) < F(".00001")
    W = [1, F("1.01"), F(".85"), F(".85")]
    K = [P, P, P - A, P - B]
    X = [
        [
            F("1.00395") * (i == j)
            - sum(lookup(K, i - k) * lookup(W, k) * lookup(K, k - j) for k in range(7))
            for j in range(7)
        ]
        for i in range(7)
    ]
    piv = positive(X)
    assert min(piv) > 0
    assert F("1.00396") ** 1000 < F(".99984") ** 1000 * F("1.01") ** 419
    assert F(".83") < F(".99984") ** 1000
    return dict(pivots_billionths_lower=piv, upper="1.00396", base=".99984")


def coefficients():
    # Intervals for h on the two far pairs and the polynomial factors.
    a = A + ERR
    b = 1 - a**2
    U = P + F("0.000001") / 7
    H = [(1 - a / P, 1 - A / U), (1 - B / P, 1 - b / U)]
    assert F("-.693") < H[0][0] <= H[0][1] < F("-.692")
    assert F(".246") < H[1][0] <= H[1][1] < F(".247")
    zeros = []
    originals = []
    for i in [2, 3]:
        u, v = L[i], J[i]
        s = abs(u) + abs(v)
        z = abs(u + v)
        w = max(abs(h - u - v) for h in H[i - 2])
        assert s <= F(".503") and z + s <= F(".83") and w + s <= F(".77")
        assert z <= 1 and w <= 1
        zeros.append(z)
        originals.append(w)
    assert 2 * max(sum(zeros), sum(originals)) <= 2
    assert 2 * J[2] == F(".074") and 2 * J[3] == F(".822")
    assert all(abs(h - J[3]) + J[3] <= F(".576") for h in H[1])
    assert F(".77") ** 2 + F(".074") * F(".822") < F(".76")
    assert F(".576") ** 3 + F(".822") ** 3 < F(".76")
    assert 2 * F(".247") * F(".411") < F(".76")
    assert F(".7") ** 7 + F(".83") ** 7 + F(".77") ** 7 < F(".76")
    assert 1000 * F(".504") ** 250 < F(".85") ** 1000
    # c_i=2 cos(2πi/7), with 0<i<4. Errors in c_1,c_2,c_3
    # are at most 4,12,1 times ERR.
    c1 = (A + 1) ** 2 - 2
    assert 0 < c1 < (a + 1) ** 2 - 2 < F("1.5")
    C = [2, c1, c1**2 - 2, -A - 1]

    def fourier(f, j):
        return f[0] + sum(f[i] * lookup(C, i * j) for i in range(1, 4))

    scores = [abs(fourier(L, j)) + F(".56") * abs(fourier(J, j)) for j in range(4)]
    assert max(scores) + 6 * 12 * ERR < F("1.623")
    assert (U * F("1.625")) ** 1000 * 1000 < F(".56") ** 420 * F(".99") ** 1000
    return dict(
        fourier_upper_millionths=[int(v * 10**6) + 9 for v in scores],
        spatial_cap=".76",
        cost_base=".99",
        large_far_base=".85",
    )


def margins():
    assert (F(".99984") / F(".9999")) ** 10000 < F(".55")
    assert F(".55") ** 20 < F("0.00001")
    assert F(".997") / F(".9999") < F(".999")
    assert F(".99") / F(".9999") < F(".999")
    assert F(".997") ** 2 > F(".81") and F(".915") ** 2 > F(".81")
    # sqrt(2^s 7^D) / tau^D is small when s/n <= .259.
    assert 2**259 * (F(7) / F("3.317667") ** 2) ** 741 < F(".94") ** 2000
    assert F(".94") ** 200 < F(".001")
    assert F("3.317668") * 2 / 7 < F(".95")
    return dict(
        length=200000, relative_deficit_base=".9999", comparison_factor="1/100000"
    )


def main():
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    spec = spec_from_file_location("flat_bounds", HERE / "flat_bounds.py")
    prior = module_from_spec(spec)
    spec.loader.exec_module(prior)
    print(
        json.dumps(
            dict(
                tilt=tilt(),
                coefficients=coefficients(),
                margins=margins(),
                integer_inputs=prior.integer(),
            ),
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
