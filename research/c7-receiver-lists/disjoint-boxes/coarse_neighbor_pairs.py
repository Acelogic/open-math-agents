"""Exact replay for coarse pattern pairs of genuine C7 neighbors.

Uses rational frequencies throughout. Logarithms and the reported exponential
rates have outward-rounded rational bounds from the existing chart verifier.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import schedule_families as s


GROUPS = {
    "weak": ((0, 2, 4, 6), (1,), (3,), (5,)),
    "strong": ((0, 2, 4), (1, 3, 5), (6,)),
}
FLAGS = tuple(product(range(2), repeat=2))
CUT = F(5, 48)


def entropy(table):
    return s.roots.entropy(table.values())


def pin_kernel(singleton_law):
    """Bayes reverse of independent Bernoulli draws on the two unpinned sites."""
    six = F(1, 7)
    free = (six - CUT) / (1 - CUT)
    both = (singleton_law[1, 1] - 2 * free * six + free**2) / (1 - free)**2
    pins = {(0, 0): 1 - 2 * CUT + both, (1, 0): CUT - both,
            (0, 1): CUT - both, (1, 1): both}
    assert all(value > 0 for value in pins.values()) and sum(pins.values()) == 1
    joint = {}
    for t, p in product(FLAGS, repeat=2):
        value = pins[p]
        for flag, pin in zip(t, p):
            value *= int(flag == 1) if pin else (free if flag else 1 - free)
        joint[t, p] = value
    assert all(sum(joint[t, p] for p in pins) == singleton_law[t] for t in FLAGS)
    assert all(sum(joint[t, p] for t in FLAGS) == pins[p] for p in FLAGS)
    kernel = {t: {p: joint[t, p] / singleton_law[t] for p in FLAGS} for t in FLAGS}
    return pins, free, kernel


def conditional_chart(phase, cells):
    terms = []
    chart = ((0, 2, 4, 6),) if phase == "weak" else (0, 2, 4, (1, 3, 5), 6)
    assert sum(sum(row) for row in cells.values()) == 1
    assert all(sum(row[i] for row in cells.values()) == F(1, 7) for i in range(7))
    for row in cells.values():
        mass = sum(row)
        if mass:
            normalized = tuple(x / mass for x in row)
            s.check_native_phase_row(phase, normalized)
            terms.append((mass, s.roots.chart_value(normalized, chart)))
    return s.shared.linear(*terms)


def phase_data(phase):
    groups = GROUPS[phase]
    group = {x: i for i, block in enumerate(groups) for x in block}
    edge_letter = tuple(zip(*s.roots.overlap.channels(phase)[0]))
    trans = s.pair_channel(phase)
    coarse, coarse_left, raw, left_with_patterns = (Counter() for _ in range(4))
    sites = defaultdict(lambda: [F(0)] * 7)
    steps = defaultdict(lambda: [F(0)] * 7)
    singleton = Counter()
    for y, z in product(range(7), repeat=2):
        q = trans[y][z] / 7
        if not q:
            continue
        a, b = group[y], group[z]
        raw[y, z] = q
        coarse[a, b] += q
        coarse_left[a] += q
        left_with_patterns[y, a, b] += q
        sites[a, b][y] += q
        steps[y, b][z] += q
        singleton[int(y == 6), int(z == 6)] += q
    assert all(coarse[a, b] == coarse[b, a] for a, b in coarse)
    assert all(raw[y, z] == raw[z, y] for y, z in raw)
    if phase == "strong":
        assert singleton == {(0, 0): F(11, 14), (0, 1): F(1, 14),
                             (1, 0): F(1, 14), (1, 1): F(1, 14)}
        pins, free, kernel = pin_kernel(singleton)
        assert free == F(13, 301)
        assert pins[1, 1] == F(11045, 165888)
    pilot_and_patterns, pilot = Counter(), Counter()
    completions = defaultdict(lambda: [F(0)] * 7)
    for row in edge_letter:
        for a, b in product(range(len(groups)), repeat=2):
            chance = sum(row[i] for i in groups[a]) * sum(row[j] for j in groups[b]) / 7
            if not chance:
                continue
            flags = (int(a == 2), int(b == 2))
            law = {(a, b): F(1)} if phase == "weak" else kernel[flags]
            for p, weight in law.items():
                mass = chance * weight
                if mass:
                    pilot_and_patterns[p, a, b] += mass
                    pilot[p] += mass
                    for i, v in enumerate(row):
                        completions[p][i] += mass * v
    assert all(sum(values) == pilot[p] for p, values in completions.items())
    assert all(sum(pilot_and_patterns[p, a, b] for p in pilot) == q
               for (a, b), q in coarse.items())
    if phase == "strong":
        assert pilot == pins
    h = {"pairs": entropy(coarse), "single": entropy(coarse_left),
         "raw": entropy(raw), "left_patterns": entropy(left_with_patterns),
         "remaining": s.shared.linear((1, entropy(pilot_and_patterns)), (-1, entropy(pilot))),
         "left_chart": conditional_chart(phase, sites),
         "step_chart": conditional_chart(phase, steps)}
    if phase == "weak":
        s.close(h["remaining"], s.shared.ZERO)
    else:
        optimal = s.shared.linear((1, h["pairs"]), (-1, entropy(singleton)),
                                  (2 * (1 - CUT), s.binary(free)))
        s.close(h["remaining"], optimal)
    rows = [(pilot[p], tuple(v / pilot[p] for v in values)) for p, values in completions.items()]
    assert all(sum(weight * row[i] for weight, row in rows) == F(1, 7) for i in range(7))
    return h, rows


def replay():
    # The existing density lower certificate uses independent translates of
    # the verified 367-word seed or an integer-weighted three-letter palette.
    seed = json.loads((HERE.parent / "phase-patterns" / "seed367.json").read_text())
    assert len(seed) == len(set(map(tuple, seed))) == 367
    assert all(len(w) == 5 and all(type(i) is int and 0 <= i < 7 for i in w) for w in seed)
    assert all(any((i-j) % 7 not in (0, 1, 6) for i, j in zip(x, y))
               for x, y in combinations(seed, 2))
    phases = [phase_data("weak"), phase_data("strong")]
    weak, strong = (x[0] for x in phases)
    h = {key: s.shared.linear((s.W, weak[key]), (s.S, strong[key])) for key in weak}
    b = s.B_OVER_7
    R = s.shared.linear((1, b), (1, h["left_patterns"]), (-1, h["pairs"]))
    W = s.shared.linear((1, b), (1, h["raw"]), (-1, h["left_patterns"]))
    E = s.shared.linear((2, b), (1, h["raw"]), (-1, h["pairs"]))
    s.close(R, h["left_chart"])
    s.close(W, h["step_chart"])
    s.close(s.plus(R, W), E)
    counts = s.counts()
    G, Q = counts["true_neighbors_of_a_root"], counts["extensions_of_a_root_candidate_pair"]
    s.close(s.plus(s.B, G), s.plus(h["pairs"], E))
    scores = []
    for tail in permutations(range(1, 7)):
        if tail[0] > tail[-1]:
            continue
        order = (0,) + tail
        terms = [(weight * mass, s.roots.labeled_price(row, order))
                 for weight, (_, rows) in zip((s.W, s.S), phases) for mass, row in rows]
        scores.append(s.shared.linear((1, s.LOG7), *terms))
    assert len(scores) == 360
    floor = s.roots.minimum(scores)
    assert floor[0] > s.B[1]
    rates = {"required_pattern_pairs": h["pairs"], "achieved_pattern_pairs": h["remaining"],
             "patterns_on_one_side": h["single"],
             "required_other_patterns_per_popular_pattern": s.shared.linear((1,h["pairs"]),(-1,h["single"])),
             "words_on_each_side_of_pair": R, "neighbors_per_word_in_pair": W,
             "edges_per_pattern_pair": E, "ordered_completions_per_edge": Q,
             "total_degree_of_each_endpoint": s.plus(G,Q), "auxiliary_cutoff":s.B,
             "seven_times_completion_density_lower_certificate": floor}
    return {"growth_bases": {key: s.rect.bracket(*value, digits=7) for key, value in rates.items()},
            "ordinary_cycle_labelings_checked": len(scores), "five_site_seed_words_checked": len(seed),
            "strong_pin_fraction": str(CUT), "strong_six_probability_at_free_site":"13/301",
            "strong_pins_joint_00_01_10_11": ["142373/165888", "6235/165888",
                                             "6235/165888", "11045/165888"]}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
