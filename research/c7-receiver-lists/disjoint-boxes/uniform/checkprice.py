"""Exact proof of the averaging inequality. Uses only Python integers.
The graph of constraints is reconstructed from displacements. Check
that no excluded column is used, apply every permutation of the three
words and require integer slack on every orbit, including coincidences.
"""

from collections import Counter
from itertools import (
    combinations_with_replacement as multis,
    permutations,
    combinations,
)
from pathlib import Path
from fractions import Fraction
import struct

# The units of the three supplied lists and their common denominator.
P, E, G = 10**12, 10**16, 10**14
Z = G * G


def mark(x, y):
    if not x % 7:
        return min(y % 7, (-y) % 7)
    if x % 7 > 3:
        x, y = -x, -y
    return 4 + (x % 7 - 1) * 7 + y % 7


def read_digit(t):
    if t < 4:
        return 0, 0, t
    return 0, 1 + (t - 4) // 7, (t - 4) % 7


def action(u, p):
    a, b, c = (read_digit(u)[i] for i in p)
    return mark(b - a, c - a)


ACTIONS = [[action(i, p) for i in range(25)] for p in permutations(range(3))]


def valid(a, dim):
    return (not any(a)) or (max(a) > 1 and not (dim == 5 and a == (0, 0, 0, 0, 3)))


def keys(dim):
    out = {}
    for k in multis(range(25), dim):
        if k in out:
            continue
        transforms = {tuple(sorted(row[t] for t in k)) for row in ACTIONS}
        if all(valid(tuple(read_digit(t)[1] for t in b), dim) for b in transforms):
            for b in transforms:
                assert b not in out
                out[b] = k
    return out


def word_pair(d):
    return tuple(mark(a, 0) for a in d)


def write_table(prices, sub, bet, path):
    # Lookup by the two differences from the first word. Every
    # noncode triple gets a sentinel, rejected if ever queried.
    words = [(i // 49, i // 7 % 7, i % 7) for i in range(343)]
    with path.open("wb") as f:
        f.write(struct.pack("=q", bet))
        for a in words:
            for b in words:
                k = tuple(sorted(mark(x, y) for x, y in zip(a, b)))
                f.write(struct.pack("=q", prices[sub[k]] if k in sub else -(2**63)))


def check_columns(gram_file, root=Path("."), table=None):
    bet, *prices = map(int, (root / "rate.txt").read_text().split())
    factors = list(map(int, (root / "eqterms.txt").read_text().split()))
    y = iter(factors)
    key = keys(5)
    sub = keys(3)
    reps = sorted(set(sub.values()))
    w = dict(zip(reps, prices, strict=True))
    assert len(w) == 423 and len(key) == 109574
    pairs = [d for d in multis(range(4), 5) if valid(d, 5)]

    def k2(p):
        return key[word_pair(p)]

    coef = Counter()

    # Add multiples of the integer equations A x = b.
    def charge():
        return next(y) * (Z // E)

    a = charge()
    coef[k2((0,) * 5)] += a
    c = charge()
    for p in pairs:
        coef[k2(p)] += c
    intercept = -a - 392 * c - bet * (Z // P)
    conditions = {}
    for p in pairs:
        r = k2(p)
        m = Counter(p)
        t = charge()
        coef[r] -= 392 * t
        one = {}
        two = {}
        for i in sorted(m):
            for u in range(4 if i == 0 else 7):
                v = charge()
                coef[r] -= v * m[i] * 56 * (2 if i == 0 and u else 1)
                one[i, u] = v
        for i, j in multis(sorted(m), 2):
            den = m[i] * (m[j] - (i == j))
            if den == 0:
                continue
            for u in range(4 if i == 0 else 7):
                for v in range(u if i == j else 0, 4 if j == 0 else 7):
                    z = charge()
                    coef[r] -= (
                        z
                        * den
                        * 8
                        * (2 if i == 0 and u else 1)
                        * (2 if j == 0 and v else 1)
                    )
                    two[i, j, u, v] = z
        conditions[p] = (t, one, two)
    assert next(y, None) is None and len(factors) == 7073
    for k, r in key.items():
        d = tuple(read_digit(t)[1] for t in k)
        e = tuple(read_digit(t)[2] for t in k)
        t, one, two = conditions[d]
        z = t + sum(one[i, u] for i, u in zip(d, e))
        for x in range(5):
            for b in range(5):
                if b != x and (d[x], e[x]) <= (d[b], e[b]):
                    z += two[d[x], d[b], e[x], e[b]]
        # Expected sum of weights in a two-band projection divided by 32.
        for i, j in combinations(range(5), 2):
            if k[i] in (0, 1, 4, 5) and k[j] in (0, 1, 4, 5):
                q = k[:i] + k[i + 1 : j] + k[j + 1 :]
                z += w[sub[q]] * (1 + (k[i] == 0)) * (1 + (k[j] == 0)) * (Z // (40 * P))
        coef[r] += z
    coef[k2((0, 0, 0, 0, 2))] += 136 * (Z // 50)
    coef[k2((0, 0, 0, 1, 2))] += 17 * (Z // 50)
    # Nonnegative on every code, since the Gram matrix comes from
    # powers.txt and each code gives a sum of squared vector norms.
    with open(gram_file) as f:
        for k, z in zip(multis(range(25), 5), map(int, f), strict=True):
            if k in key:
                coef[key[k]] += z
    assert set(coef) == set(key.values()) and len(coef) == 18897
    worst = max(coef, key=coef.get)
    print(
        "columns",
        len(coef),
        "worst orbit",
        worst,
        "slack",
        -coef[worst],
        "denominator",
        Z,
    )
    print("bound", Fraction(intercept, Z))
    assert coef[worst] <= 0
    assert intercept * 20 < 33 * Z
    if table is not None:
        write_table(w, sub, bet, table)
    return dict(
        columns=len(coef),
        ordered=len(key),
        margin=-coef[worst],
        denominator=Z,
        upper_numerator=intercept,
    )


if __name__ == "__main__":
    check_columns("gram.txt", Path(__file__).resolve().parent, Path("weights.bin"))
