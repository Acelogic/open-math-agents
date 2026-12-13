"""Check the projective tag construction and the linear-strength constants.

Failure modes include a pair of proportional columns, a nonseparating tag,
mistaking a coset for a code, lost multiplicity in a histogram, reversed
probabilistic inequalities and an inexact comparison with the growth rate.
Run on all rows. Check all pairs via the two disjoint cases of the proof.
"""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb
from pathlib import Path

D = Path(__file__).resolve().parent
P = tuple(product(range(7), repeat=3))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True)) % 7


def check(code):
    assert len(code) == len(set(code))
    count = 0
    for a, b in combinations(code, 2):
        assert any(2 <= (x - y) % 7 <= 5 for x, y in zip(a, b, strict=True))
        count += 1
    return count


def projective():
    rows = [
        tuple(i // (7**j) % 7 for j in range(5))
        for i in map(int, (D / "pair-five.txt").read_text().split())
    ]
    assert len(rows) == 367
    base_pairs = check(rows)
    prefix = [(0, 1, j) for j in range(1, 6)]
    tags = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 3), (2, 4, 1)]
    all_columns = prefix + tags
    directions = {tuple(c * v % 7 for v in a) for c in range(1, 7) for a in all_columns}
    assert len(directions) == 60 and (0, 0, 0) not in directions
    keys = [tuple(dot(a, w) for a in all_columns) for w in P]
    tag_pairs = check([k[5:] for k in keys])
    counts = [Counter() for _ in range(45)]
    digest = sha256()
    for key in keys:
        for row in rows:
            word = (
                tuple((u + v) % 7 for u, v in zip(row, key[:5], strict=True)) + key[5:]
            )
            digest.update(bytes(word))
            for h, pair in zip(counts, combinations(word, 2), strict=True):
                h[pair] += 1
    for h in counts:
        assert len(h) == 49 and set(h.values()) == {2569}
    size = len(keys) * len(rows)
    assert size == 125881 > 343**2
    checked = base_pairs * len(keys) + tag_pairs * len(rows) ** 2
    assert checked == comb(size, 2)
    return dict(
        words=size,
        coordinate_pairs=len(counts),
        frequency=2569,
        base_pairs=base_pairs,
        tag_pairs=tag_pairs,
        covered_pairs=checked,
        sha256_lex_key_input_order=digest.hexdigest(),
    )


def ratio_test(a, b, m, k):
    # Maintain a lower bound on (a/b)^s / 7^floor(k*s/m) while reading
    # the binary expansion of m. The exponent increment can be 0, 1 or 2.
    scale = 10**14
    v = scale
    s = 0
    for bit in map(int, bin(m)[2:]):
        t = 2 * s + bit
        carry = k * t // m - 2 * (k * s // m)
        assert 0 <= carry <= 2
        v = v * v * a**bit // (scale * b**bit * 7**carry)
        s = t
    assert s == m and v > scale
    return [v, scale]


def strength():
    # t=40q, q>=4. The first random linear tag uses 89q key symbols.
    p = 7**89 * F(3, 7) ** 205
    z = F(4, 99)
    r = (1 + 6 * z) ** 205 / (z**40 * 7**89)
    assert p < F(61, 100) and r < F(3, 4) and p**4 + r**4 < 1
    g = (1 + 6 * z) ** 5
    assert g < 7**3 and g * F(3, 4) ** 4 < 1
    # Append 65q five-letter blocks, adding three key symbols per block.
    assert 205 + 5 * 65 == 530 and 89 + 3 * 65 == 284
    assert 2193000 == 86 * 25500 == 40 * 54825 and 2193000 - 530 == 2192470
    assert 53 * 25500 - 284 == 1351216
    # Binomial expansion majorized termwise by the exponential series.
    exp_tail = 1 + 1 + F(1, 2) + F(1, 6) + F(1, 24) / (1 - F(1, 5))
    assert exp_tail < F(11, 4)
    assert (6 * 54825 * F(11, 4)) ** 40 < F(7**284, 50)
    # The larger positive root of 8x^3-4x^2-4x+1 is cos(pi/7).
    c = F(90096886, 10**8)
    assert F(3, 4) < c < 1 and 8 * c**3 - 4 * c**2 - 4 * c + 1 < 0
    d = F(33176665, 10**7)
    assert d < 7 * c / (1 + c)
    growth = ratio_test(d.numerator, d.denominator, 2192470, 1351216)
    return dict(
        base=2192470,
        block=2193000,
        rate_numerator=1351216,
        exponent=53 * 25500,
        key=284,
        tag=530,
        strength=40,
        denominator=54825,
        comparison=str(d),
        growth_lower_fraction=growth,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    print(
        json.dumps(
            dict(projective=projective(), linear=strength()), sort_keys=True, indent=2
        )
    )
