"""Construct the 53-input, 35-check C7 encoder and replay its finite witnesses."""

from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path


COLUMNS = ((1, 0), (0, 1), (1, 2), (1, 4), (3, 1))
PREFIX_COUNT = 49**10
SUFFIX_COUNT = 31
COLOR_COUNT = 343 * ((PREFIX_COUNT + SUFFIX_COUNT - 1) // SUFFIX_COUNT)
CERTIFICATE = Path(__file__).resolve().parents[1] / "phase-patterns" / "seed367.json"


def near(a, b):
    return len(a) == len(b) and all((x - y) % 7 in (0, 1, 6) for x, y in zip(a, b))


def label(digits, radix):
    value = 0
    for digit in reversed(digits):
        value = radix * value + digit
    return value


def digits(value, radix, length):
    out = []
    for _ in range(length):
        value, digit = divmod(value, radix)
        out.append(digit)
    assert value == 0
    return tuple(out)


def syndrome(block):
    a = sum(x * col[0] for x, col in zip(block, COLUMNS)) % 7
    b = sum(x * col[1] for x, col in zip(block, COLUMNS)) % 7
    return a + 7 * b


class Systematic35:
    def __init__(self, seed_path=CERTIFICATE):
        self.check_words = tuple(tuple(row) for row in json.loads(seed_path.read_text()))
        self.tail_words = tuple(row[2:] for row in self.check_words if row[0] < 2 and row[1] < 2)
        assert len(self.tail_words) == SUFFIX_COUNT and len(self.check_words) == 367

    def color(self, raw):
        prefix = label([syndrome(raw[i:i + 5]) for i in range(0, 50, 5)], 49)
        group, j = divmod(prefix, SUFFIX_COUNT)
        center = tuple((x - w) % 7 for x, w in zip(raw[50:53], self.tail_words[j]))
        return 343 * group + label(center, 7)

    def encode(self, raw):
        """Return the 35t check symbols for a message of 53t symbols."""
        if not raw or len(raw) % 53 or any(type(x) is not int or not 0 <= x < 7 for x in raw):
            raise ValueError("Expected a positive multiple of 53 letters in {0,...,6}.")
        output = []
        for i in range(0, len(raw), 53):
            for digit in digits(self.color(raw[i:i + 53]), 367, 7):
                output.extend(self.check_words[digit])
        return tuple(output)


def verify():
    encoder = Systematic35()
    for family, length in ((encoder.check_words, 5), (encoder.tail_words, 3)):
        assert all(len(w) == length and all(type(x) is int and 0 <= x < 7 for x in w) for w in family)
        assert all(not near(x, y) for x, y in combinations(family, 2))
    # All possible coordinate differences of two nearby five-letter words.
    differences = list(product((0, 1, 6), repeat=5))
    assert [w for w in differences if syndrome(w) == 0] == [(0,) * 5]
    translations = {syndrome(w): w for w in differences}
    assert len(translations) == 49
    for first, second in product(range(49), repeat=2):
        x = (first % 7, first // 7, 0, 0, 0)
        key = (second % 7 - x[0]) % 7 + 7 * ((second // 7 - x[1]) % 7)
        y = tuple((a + b) % 7 for a, b in zip(x, translations[key]))
        assert near(x, y) and syndrome(x) == first and syndrome(y) == second
    # Check each of the 343 translated tail codes, including wraparound.
    for center in product(range(7), repeat=3):
        translated = [tuple((a + b) % 7 for a, b in zip(center, w)) for w in encoder.tail_words]
        assert len(set(translated)) == SUFFIX_COUNT
        assert all(not near(a, b) for a, b in combinations(translated, 2))
    assert COLOR_COUNT <= 367**7
    assert Fraction(7, 2)**33 > COLOR_COUNT

    # Exercise the actual encoder at the ends of the first and last buckets,
    # at transitions in the check-word radix, and at a modular neighbor.
    ids = sorted(set([0, 1, 30, 31, 32, 48, 49, PREFIX_COUNT - 2, PREFIX_COUNT - 1] +
                     [min(PREFIX_COUNT - 1, n * SUFFIX_COUNT // 343)
                      for n in (367, 367**2, 367**4, 367**6)]))
    messages = []
    for index in ids:
        raw_prefix = tuple(v for d in digits(index, 49, 10) for v in (d % 7, d // 7, 0, 0, 0))
        for suffix in ((0, 0, 0), (6, 0, 1), (1, 6, 0)):
            raw = raw_prefix + suffix
            color = encoder.color(raw)
            assert 0 <= color < COLOR_COUNT
            checks = encoder.encode(raw)
            indices = [encoder.check_words.index(checks[i:i + 5]) for i in range(0, 35, 5)]
            assert len(checks) == 35 and label(indices, 367) == color
            messages.append((raw, checks))
    examined = 0
    for (x, fx), (y, fy) in combinations(messages, 2):
        if near(x, y):
            examined += 1
            assert not near(fx, fy)
    x, fx = messages[0]
    y, fy = messages[-1]
    assert encoder.encode(x + y) == fx + fy and len(fx + fy) == 70

    # A chain of q five-check restrictions of relative mass at least 1/K
    # implies 7^(53t) <= K^q * theta^(86t-5q). These are the exact cutoffs.
    h = Fraction(33176673, 10**7)
    lo = Fraction(33176672, 10**7)
    # The Lovász value is the root above 3 of this strictly increasing cubic.
    def cubic(x):
        return x**3 + 7 * x**2 - 49 * x + 49
    assert cubic(lo) < 0 < cubic(h)
    assert h**86 > 7**53
    multipliers = {367: 27, 392: 7}
    for k, a in multipliers.items():
        assert k * h**(86 * a - 5) < 7**(53 * a)
    assert 401**7 * h**(86 * 5 - 5 * 7) < 7**(53 * 5)
    # Price of forgetting a five-letter raw input after recording its label.
    assert h**86 / 7**53 < Fraction(10033, 10000)
    assert Fraction(10033, 10000)**48 < 49 * (lo / 7)**5
    assert 343 * 49**10 > h**37 and 343 * 48**10 > h**37
    assert 343 * 42**10 > h**36
    assert 41 * 392 + 3 * 196 < 7**5
    # Puncturing five raw sites leaves 81 coordinates. Large output fibers
    # give at most this many records per fixed 48-letter context on average.
    assert h**81 < 42 * 7**48
    assert h**5 < 402
    assert 42 * 200 + 41 * 201 < 7**5
    assert 44 * 196 + 41 * 196 < 7**5
    return {
        "raw_sites": 53, "check_sites": 35, "prefix_colors": PREFIX_COUNT,
        "tail_words": len(encoder.tail_words), "tail_translates_checked": 343,
        "five_site_differences_checked": len(differences),
        "ordered_syndrome_pairs_with_near_representatives": len(translations)**2,
        "pairs_in_check_seed_verified": len(encoder.check_words) * (len(encoder.check_words) - 1) // 2,
        "raw_colors": COLOR_COUNT, "available_check_words": 367**7,
        "end_to_end_near_pairs_checked": examined,
        "scalar_haemers_target_over_raw_coloring": str(Fraction(7, 2)**33 / COLOR_COUNT),
        "necessary_adaptive_five_check_chain": {"367": "27*q < t", "392": "7*q < t", "401": "5*q < 7*t"},
        "necessary_49_label_five_input_budget_at_33_checks": "48*q < t",
        "minimum_check_sites_at_scale_one_for_the_ten_syndromes_and_full_tail": 35,
        "some_context_minimum_distinct_outputs_for_any_five_raw_sites_at_53_33": {
            "lovasz_bound_only": 43, "using_published_five_site_bound_392": 45,
        },
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The verification requires assertions.")
    print(json.dumps(verify(), indent=2))
