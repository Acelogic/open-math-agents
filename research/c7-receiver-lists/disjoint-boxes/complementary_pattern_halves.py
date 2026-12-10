"""Rational rates for a two-step C7 count through complementary coordinate halves."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import coarse_neighbor_pairs as pairs

s = pairs.s


def phase_tables(phase):
    groups = pairs.GROUPS[phase]
    edges = tuple(zip(*s.roots.overlap.channels(phase)[0]))
    chart = s.rect.CHART[phase]
    fine = [tuple(sum(F(int(f in chart[x]), 2 * len(chart[x]))
                      for x in (e, (e + 1) % 7)) for f in range(4)) for e in range(7)]
    cells = {}
    for a, b in product(range(len(groups)), repeat=2):
        mass = F(0)
        left = [F(0)] * 7
        right = [F(0)] * 7
        completion = [F(0)] * 7
        output = [F(0)] * 4
        for row, fine_row in zip(edges, fine):
            pa = sum(row[x] for x in groups[a])
            pb = sum(row[x] for x in groups[b])
            w = pa * pb / 7
            mass += w
            for x in groups[a]:
                left[x] += row[x] * pb / 7
            for x in groups[b]:
                right[x] += row[x] * pa / 7
            for x in range(7):
                completion[x] += w * row[x]
            for f in range(4):
                output[f] += w * fine_row[f]
        if mass:
            assert all(sum(r) == mass for r in (left, right, completion, output))
            cells[a, b] = (mass, left, right, completion, output)
    assert sum(v[0] for v in cells.values()) == 1
    assert all(sum(v[j][x] for v in cells.values()) == F(1, 7)
               for j in (1, 2, 3) for x in range(7))
    rows = [tuple(x / mass for x in output) for mass, _, _, _, output in cells.values()]
    tv = max(sum(abs(x-y) for x, y in zip(r, t)) / 2 for r, t in product(rows, repeat=2))
    assert tv == (F(1, 2) if phase == "weak" else F(4, 5))
    marginal = tuple(sum(v[4][f] for v in cells.values()) for f in range(4))
    stationary = tuple(sum(F(int(f in box), 7 * len(box)) for box in chart) for f in range(4))
    assert stationary == marginal and all(marginal)
    return cells, tv


def signal(phase, a, b, extra):
    if phase == "weak":
        # Two different odd singleton labels never occur at the same site.
        assert a == 0 or b == 0 or a == b
        return max(a, b)
    if 2 in (a, b):
        return "contains six"
    return "mixed" if extra and a != b else "other"


def pilot_rows(phase, cells, extra):
    labels = Counter()
    grouped = defaultdict(lambda: [[F(0)] * 7 for _ in range(3)])
    for (a, b), (p, left, right, completion, _) in cells.items():
        label = signal(phase, a, b, extra)
        labels[label] += p
        for output, row in zip(grouped[label], (left, right, completion)):
            for i, w in enumerate(row):
                output[i] += w
    rows = []
    for lab, (left, right, completion) in grouped.items():
        assert left == right
        mass = labels[lab]
        known = tuple(x / mass for x in left)
        fresh = tuple(x / mass for x in completion)
        s.check_native_phase_row(phase, known)
        s.check_native_phase_row(phase, fresh)
        rows.append((mass, known, fresh))
    return s.roots.entropy(labels.values()), rows


def replay():
    # seed_slices checks all 367 words and all pair separations in the five-site seed.
    s.seed_slices()
    grouped = []
    chart_distance = {}
    pattern_entropies = []
    pilot_entropies = []
    for phase, weight in (("weak", s.W), ("strong", s.S)):
        cells, tv = phase_tables(phase)
        chart_distance[phase] = str(tv)
        pattern_entropies.append((weight, s.roots.entropy([row[0] for row in cells.values()])))
        subdivisions = ((F(1), False),) if phase == "weak" else ((F(9, 10), False), (F(1, 10), True))
        for portion, extra in subdivisions:
            h, rows = pilot_rows(phase, cells, extra)
            pilot_entropies.append((weight * portion, h))
            grouped.extend((weight * portion * mass, first, last) for mass, first, last in rows)
    assert sum(t[0] for t in grouped) == 1
    h_pattern = s.shared.linear(*pattern_entropies)
    h_signal = s.shared.linear(*pilot_entropies)
    bridges = s.times(F(1, 2), h_pattern)
    achieved = s.shared.linear((F(1, 2), h_pattern), (-F(1, 2), h_signal))
    counts = s.counts()
    bulk = s.plus(s.B, counts["true_neighbors_of_a_root"], counts["extensions_of_a_root_candidate_pair"])
    row_cap = s.shared.linear((1, bulk), (-1, bridges))
    bridge_cap = s.shared.linear((1, row_cap), (-1, bridges))
    local = s.times(2, row_cap)
    s.close(local, s.plus(bridges, bridge_cap, row_cap))
    cover = [[], []]
    for tail in permutations(range(1, 7)):
        if tail[0] > tail[-1]:
            continue
        order = (0,) + tail
        for k in (0, 1):
            conditioned = s.shared.linear(*[(w, s.canonical_price((x, y)[k], order))
                                            for w, x, y in grouped])
            cover[k].append(s.shared.linear((1, s.LOG7), (F(1, 2), s.roots.SEED_LOG),
                                            (F(1, 2), conditioned)))
    assert all(len(scores) == 360 for scores in cover)
    endpoints, completions = map(s.roots.minimum, cover)
    assert min(endpoints[0], completions[0]) > s.B[1]

    def library_limit(log_size):
        return s.shared.linear((1, bridges), (F(5,4), log_size), (-F(5,4), s.B))

    seed = s.times(F(1, 5), s.rect.log_bounds(367))
    published_lower = s.rect.log_bounds(F('3.258840746644975107662540776574'))
    published_walk = s.shared.linear((1, local), (4, published_lower), (-4, s.B))
    five_site_ceiling = s.times(F(1, 5), s.rect.log_bounds(392))
    assert all(bound**5 <= 392**k for k, bound in enumerate((1,3,10,33,112,392)) if k)
    error = F(1, 10000)
    loss = s.plus(s.binary(error), s.times(error, s.rect.log_bounds(12)))
    robust_five = s.plus(library_limit(five_site_ceiling), s.times(F(5, 4), loss))
    assert robust_five[1] < bridges[0]
    rates = {"one_half_pattern_count": bridges, "simultaneous_rich_bridges_constructed": achieved,
             "bulk_four_tuple_cap": bulk, "one_step_row_cap": row_cap,
             "one_prescribed_bridge_cap": bridge_cap, "two_step_cap": local,
             "two_step_count_from_rich_bridges": s.plus(achieved, bridge_cap, row_cap),
             "two_step_lower_using_published_c7_rate": published_walk,
             "seven_times_ordinary_endpoint_density": endpoints,
             "seven_times_ordinary_completion_density": completions,
             "rich_bridge_ceiling_with_seed_size_final_library": library_limit(seed),
             "rich_bridge_ceiling_with_five_site_size_final_library": library_limit(five_site_ceiling),
             "finite_bridge_ceiling_with_five_site_library_and_row_tolerance": robust_five,
             "libraries_required_at_that_tolerance": s.shared.linear((1, bridges), (-1, robust_five)),
             "five_site_library_size_ceiling": five_site_ceiling}
    return {"growth_bases": {name:s.rect.bracket(*value,digits=7) for name,value in rates.items()},
            "pair_to_single_fine_maximum_total_variation":chart_distance,
            "verified_ordinary_labelings":360, "five_site_seed_words":367,
            "strong_sites_with_extra_agreement_bit":"1/10",
            "finite_row_deficit_nats_per_site": str(2 * error**2),
            "observed_half_per_phase":"1/2"}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
