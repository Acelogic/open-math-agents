"""Exact constants and the two-letter Fourier replay for the masked pair model."""

import json
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from math import comb, factorial
from pathlib import Path


def load_algebra():
    source = Path(__file__).with_name("paired_checks.py")
    spec = spec_from_file_location("paired_checks", source)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def verify_fourier(algebra):
    half = Fraction(1, 2)

    def cosine(index):
        residue = index % 7
        return algebra.scale(algebra.COS[min(residue, 7 - residue)], half)

    def total(values):
        result = algebra.ZERO
        for value in values:
            result = algebra.add(result, value)
        return result

    c = algebra.scale(cosine(3), -1)
    denominator = algebra.inv(algebra.scale(c, 7))
    h = [algebra.mul(algebra.add(c, cosine(3 * j)), denominator) for j in range(7)]
    a = h[0]
    theta = algebra.inv(a)
    algebra.positive(algebra.sub(theta, algebra.scalar(Fraction(4147, 1250))))
    algebra.positive(algebra.sub(algebra.scalar(Fraction(83, 25)), theta))
    assert total(h) == algebra.ONE
    assert h[1] == h[6] == algebra.ZERO
    for j in (2, 3, 4, 5):
        algebra.positive(algebra.sub(h[j], algebra.scalar(Fraction(1, 14))))

    spectrum = [
        total(algebra.mul(h[j], cosine(k * j)) for j in range(7)) for k in range(7)
    ]
    beta = algebra.inv(algebra.scale(c, 2))
    assert spectrum == [
        algebra.ONE,
        algebra.ZERO,
        algebra.ZERO,
        beta,
        beta,
        algebra.ZERO,
        algebra.ZERO,
    ]

    def ordered_mass(first, second):
        if first == 0:
            return algebra.mul(a, h[second])
        return algebra.scale(h[first], Fraction(1, 7))

    def ordered_transform(first, second):
        if second == 0:
            return spectrum[first]
        return algebra.mul(a, spectrum[second])

    words = list(product(range(7), repeat=2))
    mass = {
        (x, y): algebra.scale(algebra.add(ordered_mass(x, y), ordered_mass(y, x)), half)
        for x, y in words
    }
    assert total(mass.values()) == algebra.ONE and mass[0, 0] == algebra.mul(a, a)
    for x, y in words:
        if (x, y) != (0, 0) and x in (0, 1, 6) and y in (0, 1, 6):
            assert mass[x, y] == algebra.ZERO
    for k, j in words:
        empirical = total(
            algebra.mul(mass[x, y], cosine(k * x + j * y)) for x, y in words
        )
        formula = algebra.scale(
            algebra.add(ordered_transform(k, j), ordered_transform(j, k)), half
        )
        assert empirical == formula


def verify_all_scales():
    theta_lower = Fraction(4147, 1250)
    theta_upper = Fraction(83, 25)
    assert theta_lower**86 > 7**53
    raw_gain = (7 / theta_upper) ** 53
    assert raw_gain / 4 > 2
    # A specified nonconfusable difference on one pair survives the mask
    # with probability greater than (3/7)^(33t)/(594t).
    prefactor = Fraction(1, 33 * 14 * 7) * Fraction(7, 3) ** 2
    assert prefactor == Fraction(1, 594)
    union_base = Fraction(3, 7) ** 33 * raw_gain / 16
    assert union_base > 2 and union_base * prefactor / 4 > Fraction(11, 4)
    smallest_n = 7**53
    assert 20 * 33**2 // 2 < smallest_n
    assert 4 <= smallest_n and 32 <= smallest_n
    # For N>=7^53, exp(x)>x^8/8! at x=N/98 bounds the total bad
    # probability below the finite-dimensional separating-hyperplane margin.
    assert smallest_n**2 > 16 * factorial(8) * 98**8
    cube_size = 2**53
    signatures = 7**16
    assert 2**106 > 100**2 * 7**33
    assert comb(9, 2) == 36 and 8 * 6**36 * 2**477 < 7**258
    reciprocal_limit = Fraction(1, 3)
    assert (1 + reciprocal_limit) / (1 - 7 * reciprocal_limit**2) == 6
    return {
        "cube_agreement_lower_at_scale_one": (cube_size + signatures - 1) // signatures,
        "cube_agreement_lower_base": 100,
        "simultaneous_model_excludes_agreement_size": 9,
        "single_direction_tests_at_scale_one": 20 * comb(33, 2),
        "retained_independence_fraction_base": "1/4",
        "masked_pair_probability_prefactor": str(prefactor),
        "tail_exponent_per_input_lower": "11/4",
        "theta_interval": [str(theta_lower), str(theta_upper)],
        "raw_message_count_at_scale_one": smallest_n,
    }


def replay_adaptive_boxes():
    """Encode seven successive six-by-six boxes with permanent answers on overlaps."""
    raw_words = list(product(range(7), repeat=2))
    palette = list(product((0, 2, 4), repeat=4))
    answers = {}
    rounds = []
    for step in range(7):
        unseen = [word for word in raw_words if word not in answers]
        target = unseen[0] if unseen else raw_words[step]
        # The next query reads earlier output values and includes a new word
        # whenever any remain. Both omitted symbols differ from the target.
        feedback = sum(sum(value) for value in answers.values())
        missing = tuple(
            (x + 1 + (feedback + step + i) % 6) % 7 for i, x in enumerate(target)
        )
        previous = answers.copy()
        for word in raw_words:
            if word in answers or any(x == y for x, y in zip(word, missing)):
                continue
            first, second = (((x - y - 1) % 7) % 2 for x, y in zip(word, missing))
            answers[word] = palette[4 * step + 2 * first + second]
        assert all(answers[word] == value for word, value in previous.items())
        near_pairs = 0
        for (x, fx), (y, fy) in combinations(answers.items(), 2):
            if all((a - b) % 7 in (0, 1, 6) for a, b in zip(x, y)):
                near_pairs += 1
                assert any((a - b) % 7 not in (0, 1, 6) for a, b in zip(fx, fy))
        rounds.append(
            {"missing": missing, "words": len(answers), "near_pairs": near_pairs}
        )
    assert len(answers) == 49
    return rounds


def verify_input_boxes(algebra):
    seed_path = (
        Path(__file__).resolve().parent.parent / "phase-patterns" / "seed367.json"
    )
    algebra.seed(seed_path)
    for missing in range(7):
        colors = {j: ((j - missing - 1) % 7) % 2 for j in range(7) if j != missing}
        for j in colors:
            adjacent = (j + 1) % 7
            if adjacent in colors:
                assert colors[j] != colors[adjacent]
    palette = 367**6 * 3**3
    assert palette > 7 * 2**53
    assert 3**5 < 367 < Fraction(7, 2) ** 5
    assert Fraction(6, 7) ** 4 > Fraction(1, 2)
    assert Fraction(367**64, 2**110 * 7**155) > Fraction(65, 64) ** 5
    assert Fraction(129, 128) ** 128 > 2
    assert Fraction(65, 64) / Fraction(129, 128) == Fraction(130, 129)
    first_scale = 2048
    assert Fraction(130, 129) ** first_scale > 4 * (62 * first_scale + 2)
    assert 62 * first_scale + 2 > 129 * 62
    return {
        "adaptive_two_input_replay": replay_adaptive_boxes(),
        "separated_output_words_at_scale_one": palette,
        "all_coordinates_restricted_family_base": 7,
        "full_raw_coordinates_per_scale": 31,
        "family_size_at_first_large_scale": 2 ** (first_scale // 128),
        "large_scale_starts_at": first_scale,
        "family_size_exponent_denominator": 128,
    }


if __name__ == "__main__":
    algebra = load_algebra()
    verify_fourier(algebra)
    directions = algebra.DIRECTIONS
    assert len(directions) == 20
    assert all(abs(x) >= 2 or abs(y) >= 2 for x, y in directions)
    report = verify_all_scales()
    report["input_box_families"] = verify_input_boxes(algebra)
    report["two_letter_fourier_coefficients_checked"] = 49
    report["two_check_difference_classes"] = len(directions)
    print(json.dumps(report, indent=2, sort_keys=True))
