"""Exact type and coverage certificates for packed seven-cycle schedules."""

from fractions import Fraction as F
from itertools import combinations, permutations
from math import factorial, prod
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import schedule_families as schedules


def schedule_channel(phase):
    rows = schedules.roots.profile_rows(phase)
    channel = tuple(tuple(7 * mass * candidate[y] for mass, _, candidate in rows)
                    for y in range(7))
    assert all(sum(row) == 1 for row in channel)
    return channel


def posterior_cells(phase, arity, classify=False):
    """Joint mass of the hidden letter and the unordered observations."""
    channel = schedule_channel(phase)
    cells = {}
    for histogram in schedules.roots.overlap.compositions(arity, len(channel[0])):
        multiplicity = factorial(arity) // prod(factorial(num) for num in histogram)
        row = tuple(F(multiplicity, 7) * prod(p**v for p, v in zip(law, histogram))
                    for law in channel)
        if not any(row):
            continue
        key = row.index(max(row)) if classify else histogram
        if key not in cells:
            cells[key] = [F(0)] * 7
        for y, mass in enumerate(row):
            cells[key][y] += mass
    assert all(sum(row[y] for row in cells.values()) == F(1, 7) for y in range(7))
    return [(sum(row), tuple(mass / sum(row) for mass in row)) for row in cells.values()]


def hidden_entropy(phase, arity):
    if arity is None:
        channel = schedule_channel(phase)
        groups = [channel.count(law) for law in set(channel)]
        assert sorted(groups) == [1, 1, 1, 4]
        return schedules.shared.linear(*[(F(size, 7), schedules.rect.log_bounds(size))
                                         for size in groups])
    return schedules.shared.linear(*[(mass, schedules.roots.entropy(row))
                                     for mass, row in posterior_cells(phase, arity)])


def coverage_certificate(arity, classify, include_extensions):
    rows = {}
    for phase in ("weak", "strong"):
        matrix = schedules.pair_channel(phase)
        rows[phase] = []
        for p, y in posterior_cells(phase, arity, classify=classify):
            z = tuple(sum(y[a] * matrix[a][b] for a in range(7)) for b in range(7))
            rows[phase].append((p, y, z))
    root, extension = [], []
    for tail in permutations(range(1, 7)):
        if tail[0] > tail[-1]:
            continue
        order = (0,) + tail
        scores = [[], []]
        for phase, freq in (("weak", schedules.W), ("strong", schedules.S)):
            for p, y, z in rows[phase]:
                scores[0].append((freq * p, schedules.canonical_price(y, order)))
                if include_extensions:
                    scores[1].append((freq * p, schedules.canonical_price(z, order)))
        root.append(schedules.plus(schedules.LOG7, schedules.shared.linear(*scores[0])))
        if include_extensions:
            extension.append(schedules.plus(schedules.LOG7, schedules.shared.linear(*scores[1])))
    assert len(root) == 360 and len(extension) == (360 if include_extensions else 0)
    minimums = [schedules.roots.minimum(group) for group in (root, extension) if group]
    assert all(value[0] > schedules.B[1] for value in minimums)
    return minimums


def auxiliary_density(arity, classify):
    """Return seven times the least auxiliary-state density in a conditional type."""
    weak_charts = [(group,) for group in combinations(range(7), 4)]
    strong_charts = []
    for marked in combinations(range(7), 3):
        for wildcard in marked:
            first, second = (i for i in marked if i != wildcard)
            for singleton in range(7):
                if singleton not in marked:
                    other = tuple(i for i in range(7) if i not in marked and i != singleton)
                    strong_charts.append((first, second, wildcard, other, singleton))
    assert len(weak_charts) == 35 and len(strong_charts) == 420
    rates = {}
    for phase in ("weak", "strong"):
        rows = posterior_cells(phase, arity, classify=classify)
        entropy = schedules.shared.linear(*[(p, schedules.roots.entropy(y)) for p, y in rows])
        for name, charts in (("weak", weak_charts), ("strong", strong_charts)):
            values = [schedules.shared.linear(*[(p, schedules.roots.chart_value(y, chart))
                                                 for p, y in rows]) for chart in charts]
            minimum = schedules.roots.minimum(values)
            rates[phase, name] = schedules.shared.linear((1, minimum), (-1, entropy))
    native_site = schedules.shared.linear((schedules.W, rates["weak", "weak"]),
                                          (schedules.S, rates["strong", "strong"]))
    other_site = schedules.shared.linear((schedules.W, rates["weak", "strong"]),
                                         (schedules.W, rates["strong", "weak"]),
                                         (F(14, 16), rates["strong", "strong"]))
    return schedules.plus(schedules.LOG7, schedules.roots.minimum((native_site, other_site)))


def replay():
    counts = schedules.counts()
    pack = counts["geometrically_incompatible_schedules_forced"]
    single = counts["candidates_in_one_schedule"]
    service = counts["incompatible_schedules_per_such_candidate"]
    schedules.close(schedules.shared.linear((1, pack), (1, single), (-1, service)), schedules.B)
    assert service[0] > 0
    bracket = lambda x: schedules.rect.bracket(*x, digits=7)
    gamma = {}
    blind = {}
    for k in (1, 2, 3, 5, 8, 17, 18, 24, None):
        h = schedules.shared.linear((schedules.W, hidden_entropy("weak", k)),
                                    (schedules.S, hidden_entropy("strong", k)))
        g = schedules.plus(schedules.B_OVER_7, h)
        gamma[k] = g
        if k is not None:
            blind[k] = schedules.shared.linear((k, single), (1-k, schedules.B))
            if k >= 2:
                assert g[0] > blind[k][1]
    schedules.close(gamma[1], single)
    assert blind[17][0] > 0 > blind[18][1]
    assert all(gamma[a][0] > gamma[b][1] for a,b in
               ((1,2),(2,3),(3,5),(5,8),(8,17),(17,18),(18,24),(24,None)))
    weak = schedule_channel("weak")
    pins = [row[0] for row in schedule_channel("strong")]
    weak_agree = sum(v*v for row in weak for v in row)/7
    strong_intersection = sum(v*v for v in pins)/7
    assert weak_agree == F(13,28)
    assert strong_intersection == F(11,448) < 2*schedules.A - schedules.SIX
    result = {
        "packing": bracket(pack), "uniform_per_word_service": bracket(service),
        "forced_distinct_serving_words": bracket(schedules.B),
        "typical_shared_candidates": {str(k) if k else "limit": bracket(v) for k,v in gamma.items()},
        "unconditioned_double_count": {k: bracket(v) for k,v in blind.items()},
        "typical_pair_weak_agreement": str(weak_agree),
        "typical_pair_strong_pin_intersection": str(strong_intersection),
        "true_full_degree_words_with_many_pair_completion_schedules":
            bracket(schedules.times(schedules.S, schedules.strong_root(schedules.COARSER))),
    }
    pair_ordinary, = coverage_certificate(2, classify=False, include_extensions=False)
    pair_aux = auxiliary_density(2, classify=False)
    assert pair_ordinary[0] > pair_aux[1] and pair_aux[0] > schedules.B[1]
    pair_capacity = schedules.shared.linear((1, gamma[2]), (1, pair_aux), (-1, schedules.B))
    result["pair_type"] = {"sharp_actual_candidate_base": bracket(pair_capacity),
                           "ordinary_density_times_seven": bracket(pair_ordinary),
                           "auxiliary_density_times_seven": bracket(pair_aux)}
    root, follow = coverage_certificate(24, classify=True, include_extensions=True)
    coarse_aux = auxiliary_density(24, classify=True)
    density = schedules.roots.minimum((root, coarse_aux))
    assert density[0] > pair_aux[1] and follow[0] > schedules.B[1]
    gain = schedules.shared.linear((1, density), (-1, schedules.B))
    result["twenty_four_schedule_certificates"] = {
        "ordinary_shared_word_density_times_seven": bracket(root),
        "ordinary_extension_density_times_seven": bracket(follow),
        "auxiliary_shared_word_density_times_seven": bracket(coarse_aux),
        "full_service_multiplicative_gain_for_all_k_ge_24": bracket(gain),
        "actual_fully_serving_candidates_at_24": bracket(schedules.plus(gain, gamma[24]))}
    return result


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2, sort_keys=True))

