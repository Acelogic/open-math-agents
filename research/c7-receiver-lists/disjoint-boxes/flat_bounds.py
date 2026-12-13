"""Exact checks for the constants in the flat-pair results.

Possible errors include reversing a tilted tail, using a rounded root
on the wrong side, losing one reflected copy in rounding, testing
incompatible block sizes, or accidentally treating near pairs as edges
of the separation graph. All large comparisons use integer arithmetic.
These checks accompany the analytic proofs. They do not construct
an exponentially large table or prove the capacity claim.
"""

from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
LO, HI = F(3317667, 10**6), F(3317668, 10**6)
LARGE = 200_000


def lower_codes():
    rows = tuple(map(int, (HERE / "pair-five.txt").read_text().split()))
    assert len(rows) == len(set(rows)) == 367 and all(0 <= w < 7**5 for w in rows)
    for x, y in combinations(rows, 2):
        assert any(2 <= (x // 7**j - y // 7**j) % 7 <= 5 for j in range(5))
    ten = [
        (0, 0),
        (0, 2),
        (1, 4),
        (2, 0),
        (2, 2),
        (3, 4),
        (4, 1),
        (4, 6),
        (5, 3),
        (6, 5),
    ]
    for x, y in combinations(ten, 2):
        assert any(2 <= (a - b) % 7 <= 5 for a, b in zip(x, y, strict=True))
    remainders = [1, 3, 10, 30, 100]
    assert all((F(5, 4) * m) ** 5 >= 367**i for i, m in enumerate(remainders))
    return remainders


def prices():
    a = F(100036, 100000)
    b = F(10001, 10000)
    p = HI / 7
    assert 2 * p < F(95, 100) and 367 > 2**5
    # Raise the price ratio to power 5000. Keep the fifth root exact.
    z = (a**1000 * (2 * p) ** 259 * HI**741) ** 5 / 367**741
    assert z < F(914, 1000)
    assert F(914, 1000) ** 40 < F(3, 100)
    assert LARGE == 5000 * 40 and F(5, 4) * F(3, 100) < F(1, 25)
    assert 259 * 22 < 7 * 1000 and 3**10 > 1000
    assert a**2192 > F(176, 100) * b**2193 and F(176, 100) ** 1000 > 7**284
    assert 2192470 > 2192000
    assert 20 * 2193000 * 1000 < 27 * 741 * 2192470
    spec = spec_from_file_location("uniform_tags", HERE / "uniform_tags.py")
    tags = module_from_spec(spec)
    spec.loader.exec_module(tags)
    tag = tags.strength()
    assert tag["block"] == 2193000 and tag["base"] == 2192470
    assert tag["key"] == 284 and tag["strength"] == 40
    assert tag["exponent"] == 1351500 == tag["rate_numerator"] + tag["key"]
    assert F(*tag["growth_lower_fraction"]) > F(137, 100)
    assert F(137, 100) ** 9 > 14
    return {
        "blocks": lower_codes(),
        "region_dimension_per_1000": 741,
        "pieces_base": str(a),
        "lifted_pieces_base": str(b),
        "lifted_ratio": "20/27",
        "fifth_power_thousand_bound": "914/1000",
        "lifted_growth_lower": tag["growth_lower_fraction"],
    }


def pair():
    # The interval for tau comes from PairSeed.bounds. Also check both
    # endpoints via the numerator of the cubic after c = tau/(7-tau).
    def cubic(x):
        c = x / (7 - x)
        assert F(9, 10) < c < 1
        return 8 * c**3 - 4 * c**2 - 4 * c + 1

    assert cubic(LO) < 0 < cubic(HI)
    assert F(90, 7) ** 7 * F(22, 15) ** 22 <= F(93, 100) * LO**22
    assert 400 * F(93, 100) ** 100 <= 1
    assert 7 * F(1, 2) ** 5 * 2 <= F(1, 2)
    assert F(9, 5) + 3 * F(2, 256) < 2
    assert F(14 * 2, 256) <= 1 and F(6, 256) < F(1, 10)
    assert 30**33 * (F(6, 5) * HI / 7) ** 200 < F(54, 100)
    assert F(54, 100) ** 11 < F(1, 256)
    return {
        "minimum_length": 2200,
        "strength": "7/22",
        "simultaneous_ball": "33/200",
        "budget": "1/256",
        "lo": str(LO),
        "hi": str(HI),
    }


def integer():
    # Uniform estimates used for all n >= LARGE. Negative exponent
    # estimates use 0.999. Positive estimates use 1.03, with room to
    # absorb a linear factor by induction from 2000.
    assert LARGE == 200 * 1000
    assert F(999, 1000) ** 1000 < F(3, 8)
    assert F(3, 8) ** 200 < F(1, 10**80)
    assert F(103, 100) ** 2000 > 10**10 * 2001
    assert F(103, 100) > F(2002, 2001)
    # Number of off-diagonal draws <= 7^n. The Fourier tail is
    # one-sided with interval length 4 per draw, including reflection.
    assert LO**2 * F(81, 100) ** 2 / 7 > F(103, 100)
    assert 14**2 * 8 * 100**2 * 10 < 10**10
    assert F(7, 16) ** 100 < F(1, 4 * 16**15) and F(7, 2**10) < F(1, 4)
    assert F(1, LO) < F(915, 1000)
    assert F(7, LO**2) * F(103, 100) < F(915, 1000)
    assert F(7, 10) < F(915, 1000) ** 4
    assert LO**2 / 7 > F(3, 2) and 25 * 10**10 > 14 * 8 * 10
    assert F(1, 2) - F(1, 100) == F(49, 100)
    # Conditional on one specified pair, every other pair has a
    # uniform difference before the density adjustment.
    assert 4 * F(4, 7) ** 4 < F(81, 100) ** 4
    options = []
    for num, den, z, decay, growth in [
        (33, 200, 30, F(997, 1000), F(1001, 1000)),
        (7, 50, 37, F(915, 1000), F(103, 100)),
    ]:
        assert z**num * ((1 + F(6, z)) * HI / (7 * decay)) ** den < 1
        assert F(915, 1000) <= decay <= F(997, 1000)
        assert growth**2 * decay <= F(999, 1000)
        assert growth**6 * F(81, 100) <= F(999, 1000)
        options.append(
            {
                "radius": str(F(num, den)),
                "tilt": z,
                "decay": str(decay),
                "labels_base": str(growth),
            }
        )
    # g <= 1.8 gives the bound s - .9 s^2 + .9 a^2.
    # The scalar quadratic is increasing up to 5/9.
    assert 1 + F(7, 10) + F(8, 10**80) < F(18, 10)
    assert 2 * F(9, 10) * F(5, 9) == 1
    assert F(49, 100) * F(99, 100) * F(5, 9) > F(1, 4)
    assert F(49, 100) * F(1, 200) * 200 > F(1, 4)
    return {
        "minimum_length": LARGE,
        "options": options,
        "denominator_factor": 14,
        "relative_margin_base": "81/100",
        "hypermetric_share": "1/2",
    }


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    print(
        json.dumps(
            dict(model=pair(), integer=integer(), price=prices()),
            sort_keys=True,
            indent=2,
        )
    )
