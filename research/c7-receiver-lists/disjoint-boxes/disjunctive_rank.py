"""Replay a submodular rank certificate for the disjunctive square of C7."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import sys


SIDE = 7
FULL = (1 << 49) - 1
LINE = (1 << 7) - 1
PERMUTATIONS = [
    tuple((sign * i + shift) % SIDE for i in range(SIDE))
    for sign in (1, -1) for shift in range(SIDE)
]
LINE_IMAGES = [
    [sum(1 << perm[j] for j in range(SIDE) if mask >> j & 1) for mask in range(128)]
    for perm in PERMUTATIONS
]


@lru_cache(maxsize=None)
def orbit(mask):
    """Canonical orbit of a board under dihedral axis maps and transposition."""
    assert isinstance(mask, int) and 0 <= mask <= FULL
    rows = [(mask >> (7 * i)) & LINE for i in range(SIDE)]
    cols = [sum(((row >> j) & 1) << i for i, row in enumerate(rows)) for j in range(SIDE)]
    best = FULL
    for lines in (rows, cols):
        for images in LINE_IMAGES:
            forward = reverse = 0
            for i, row in enumerate(lines):
                forward |= images[row] << (7 * i)
                reverse |= images[row] << (7 * (6 - i))
            for _ in range(SIDE):
                best = min(best, forward, reverse)
                forward = (forward >> 7) | ((forward & LINE) << 42)
                reverse = (reverse >> 7) | ((reverse & LINE) << 42)
    return best


def members(mask):
    return [i for i in range(49) if mask >> i & 1]


def adjacent(v, w):
    return (v // 7 - w // 7) % 7 in (1, 6) or (v % 7 - w % 7) % 7 in (1, 6)


def check_extension(small, large, witnesses):
    """Each witness decodes outside small and independently of the others."""
    assert 0 <= witnesses <= FULL and not (small & ~large)
    assert not (witnesses & ~large or witnesses & small)
    for v in members(witnesses):
        assert all(not adjacent(v, w) for w in members(small | witnesses))
    return witnesses.bit_count()


def verify_row(kind, masks):
    if kind == "independent":
        small, large, witnesses = masks
        bound = check_extension(small, large, witnesses)
        return [(large, 1), (small, -1)], bound
    if kind == "submodular":
        x, y, inner, outer, witnesses = masks
        assert not (inner & ~(x & y))
        bound = check_extension(outer, x | y, witnesses)
        return [(x, 1), (y, 1), (inner, -1), (outer, -1)], bound
    if kind == "growth_upper":
        small, large = masks
        assert not (small & ~large)
        return [(small, 1), (large, -1)], -(large ^ small).bit_count()
    if kind == "cardinality":
        (mask,) = masks
        return [(mask, -1)], -mask.bit_count()
    if kind == "nonnegative":
        (mask,) = masks
        return [(mask, 1)], 0
    raise ValueError(f"Unknown certificate row {kind!r}")


def theta_square_interval():
    # cos(pi/7) is the root of the following cubic in (3/4,1).
    low, high = Fraction(90096, 100000), Fraction(90098, 100000)
    def polynomial(x):
        return 8 * x**3 - 4 * x**2 - 4 * x + 1
    assert polynomial(low) < 0 < polynomial(high)
    return tuple((7 * x / (1 + x))**2 for x in (low, high))


def systematic_comparison():
    seed_path = Path(__file__).resolve().parents[1] / "phase-patterns" / "seed367.json"
    words = json.loads(seed_path.read_text())
    assert len(words) == 367
    assert all(len(x) == 5 and all(type(a) is int and 0 <= a < 7 for a in x) for x in words)
    for x, y in combinations(words, 2):
        assert any((a - b) % 7 in (2, 3, 4, 5) for a, b in zip(x, y))
    source_code = len(words)**10 * 3**3
    ratio = Fraction(source_code, 2**33 * 7**20)
    assert ratio > Fraction(87, 50)
    return {
        "source_code_on_53_sites": source_code,
        "target_over_source_lower_bound_at_scale_one": str(ratio),
    }


def verify(path):
    data = json.loads(path.read_text())
    totals = defaultdict(Fraction)
    rhs = Fraction(0)
    counts = defaultdict(int)
    for kind, weight, *masks in data["inequalities"]:
        weight = Fraction(weight)
        assert weight > 0 and all(type(m) is int and 0 <= m <= FULL for m in masks)
        terms, bound = verify_row(kind, masks)
        counts[kind] += 1
        for mask, coefficient in terms:
            totals[orbit(mask)] += weight * coefficient
        rhs += weight * bound
    coefficient = totals.pop(FULL)
    assert coefficient > 0
    # A nonzero residual on a proper board can be bounded by its size or zero.
    # The empty board has rank zero.
    residual = {m: c for m, c in totals.items() if m and c}
    penalty = sum(max(c, 0) * m.bit_count() for m, c in residual.items())
    lower = (rhs - penalty) / coefficient
    assert lower == Fraction(data["certified_lower_bound"])
    low, high = theta_square_interval()
    assert 11 < low < high < Fraction(1101, 100)
    possible = []
    for u in range(1, 50):
        for r in range(1, u + 1):
            cost = Fraction(49 * r, u)
            assert cost <= low or cost >= high
            if lower <= cost <= low:
                possible.append({"vertices": u, "rank": r, "translated_cost": str(cost)})
    return {
        "certified_lower_bound": str(lower),
        "inequality_counts": dict(sorted(counts.items())),
        "proper_nonempty_orbits_with_residual": len(residual),
        "residual_penalty_before_normalization": str(penalty),
        "possible_single_patch_parameters_below_theta_squared": possible,
        "direct_systematic_fractional_haemers_comparison": systematic_comparison(),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Certificate replay requires Python assertions.")
    default = Path(__file__).with_name("disjunctive-rank-certificate.json")
    print(json.dumps(verify(Path(sys.argv[1]) if len(sys.argv) > 1 else default), indent=2))
