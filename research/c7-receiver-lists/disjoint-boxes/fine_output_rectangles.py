"""Exact occupancy, coarse-cell and candidate bounds for the seven-cycle."""
from fractions import Fraction as F
from itertools import combinations, permutations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import schedule_families as s

linear = s.shared.linear
entropy = s.roots.entropy
log = s.rect.log_bounds
WEAK = ((0, 2, 4, 6), (1,), (3,), (5,))
STRONG = ((0, 2, 4), (1, 3, 5), (6,))


def growth(values):
    return {name: s.rect.bracket(*value, digits=8) for name, value in values.items()}


def group_laws(groups):
    return [(F(len(group), 7), tuple(F(int(i in group), len(group)) for i in range(7)))
            for group in groups]


def root_cells():
    cut = s.COARSER
    pinned = [(cut, (F(0),)*6 + (F(1),)),
              (1-cut, (s.SIX/(1-cut),)*6 + ((s.SIX-cut)/(1-cut),))]
    fixed = group_laws(tuple((i,) for i in range(7)))
    return {
        "free": {p: [(F(1), s.UNIFORM)] for p in ("weak", "strong")},
        "pin": {"weak": group_laws(WEAK), "strong": pinned},
        "anchor": {p: fixed for p in ("weak", "strong")},
        "coarse": {"weak": group_laws(WEAK), "strong": group_laws(STRONG)}
    }


def candidate_prices():
    rows = {}
    for schedule, phases in root_cells().items():
        rows[schedule] = []
        for phase, freq in (("weak", s.W), ("strong", s.S)):
            channel = s.pair_channel(phase)
            cells = phases[phase]
            assert all(sum(m*p[i] for m, p in cells) == s.SIX for i in range(7))
            for mass, root in cells:
                q = tuple(sum(root[i]*channel[i][j] for i in range(7)) for j in range(7))
                s.check_native_phase_row(phase, q)
                rows[schedule].append((freq*mass, q))
    coarse, mixed = [], []
    for tail in permutations(range(1, 7)):
        if tail[0] > tail[-1]:
            continue
        order = (0,)+tail
        costs = {key: linear((1, s.LOG7), *((p, s.canonical_price(q, order)) for p, q in data))
                 for key, data in rows.items()}
        coarse.append(costs["coarse"])
        # On opposite halves use 1/5 free + 4/5 pinned, and 3/4 pinned + 1/4 anchored.
        mixed.append(linear((F(1, 10), costs["free"]), (F(31, 40), costs["pin"]),
                            (F(1, 8), costs["anchor"])))
    assert len(coarse) == len(mixed) == 360
    coarse, mixed = map(s.roots.minimum, [coarse, mixed])
    assert min(coarse[0], mixed[0]) > s.B[1]
    return growth({"fixed_coarse_candidate_times_seven": coarse, "mixed_candidate_times_seven": mixed})


def check_chart_pairs():
    letters = set(range(7))
    tests = {k: 0 for k in ("ordinary", "weak", "strong")}
    target = [tuple(combinations(g, 2)) for g in STRONG[:2]]

    def check(name, confusable):
        assert any(not confusable(a, b) for triangle in target for a, b in triangle)
        tests[name] += 1

    for tail in permutations(range(1, 7)):
        if tail[0] < tail[-1]:
            order = (0,)+tail
            check("ordinary", lambda a, b: (order.index(a)-order.index(b)) % 7 in (0, 1, 6))
    for block in combinations(range(7), 4):
        check("weak", lambda a, b: a in block and b in block)
    for marked in combinations(range(7), 3):
        for wildcard in marked:
            for singleton in letters.difference(marked):
                other = letters.difference(marked, [singleton])
                check("strong", lambda a, b: (a in other and b in other) or
                      (a in marked and b in marked and wildcard in (a, b)))
    assert tests == {"ordinary": 360, "weak": 35, "strong": 420}
    return tests


def header_rates():
    channel = s.pair_channel("strong")
    joint = [sum(s.SIX*channel[i][j] for i in a for j in b) for a in STRONG for b in STRONG]
    assert sum(joint) == 1 and all(p > 0 for p in joint)
    missing = s.times(F(1, 224), log(F(6, 7)))
    collision = s.times(F(-1, 32), entropy(joint))
    assert max(missing[1], collision[1]) < 0
    return growth({"missing_a_raw_pair_upper": missing, "identical_pattern_headers": collision})


def replay():
    schedule = s.variant(s.COARSER, F(0))
    rho = schedule["exact_root_rate"]
    wildcard = s.S*s.SIX/2
    marked = 3*wildcard
    local = s.times(2*(marked-wildcard), s.LOG2)
    coarse_half = linear((s.W/2, entropy([F(len(g), 7) for g in WEAK])),
                         (s.S/2, entropy([F(len(g), 7) for g in STRONG])))
    half_fine = linear((1, coarse_half), (marked, s.LOG2))
    half_box = linear((s.W/2, entropy([F(len(g), 7) for g in WEAK])),
                      (s.S/2, entropy([s.SIX]*3 + [3*s.SIX, s.SIX])))
    half = s.times(F(1, 2), s.B)
    s.close(linear((2, coarse_half), (1, local)), s.B)
    s.close(half_fine, linear((1, half), (wildcard, s.LOG2)))
    free = 1-s.COARSER
    fine_group = s.SIX/free
    sing = (s.SIX-s.COARSER)/free
    pin_coarse = s.times(s.S*free, entropy((3*fine_group, 3*fine_group, sing)))
    pin_box_half = s.times(s.S*free/2, entropy((fine_group, fine_group, fine_group,
                                                3*fine_group, sing)))
    s.close(linear((1, pin_coarse), (1, local)), rho)
    sigma = s.times(F(1, 5), log(367))
    beginnings = linear((F(1, 10), sigma), (F(2, 5), rho))
    rights = s.times(F(3, 8), rho)
    space = linear((F(1, 5), half_box), (F(4, 5), pin_box_half))
    load = linear((1, beginnings), (1, rights), (-1, space))
    heavy = linear((1, s.B), (-1, half_box))
    assert beginnings[0] > heavy[1] and rights[0] > log(F("1.3972"))[1]
    assert space[0] > half[1] and load[0] > log(F("1.2273"))[1]
    assert wildcard == F(15, 224) and marked == F(45, 224)
    return {
        "marked_sites_per_half_per_physical_length": str(marked),
        "wildcards_per_half_per_physical_length": str(wildcard),
        "local_pair_separation_checks": check_chart_pairs(),
        "failure_bases_per_full_header": header_rates(),
        "ordinary_candidate_prices": candidate_prices(),
        "growth_bases": growth({
            "cutoff": s.B, "required_complete_right_boxes": half,
            "previous_required_beginnings_per_box": heavy, "fine_outputs_per_half": half_fine,
            "max_roots_per_coarse_cell_and_disjoint_grids": local,
            "required_grid_rich_coarse_cells": s.times(2, coarse_half),
            "constructed_grid_rich_coarse_cells": pin_coarse,
            "dense_example_beginnings_per_complete_box": beginnings,
            "dense_example_simultaneous_complete_boxes": rights,
            "wide_example_simultaneous_complete_boxes": space,
            "wide_example_beginnings_per_complete_box": load,
            "designated_root_population_in_each_example": linear((1, beginnings), (1, rights))
        })
    }


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
