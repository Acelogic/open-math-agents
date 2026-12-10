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



def upper_fifth_root(value):
    """Round the positive fifth root up on a rational grid."""
    unit = 10**10
    low, high = 0, unit
    target = unit**5 * value.numerator
    assert 0 < value <= 1
    while low < high:
        middle = (low + high) // 2
        if middle**5 * value.denominator < target:
            low = middle + 1
        else:
            high = middle
    assert (high-1)**5 * value.denominator < target <= high**5 * value.denominator
    return F(high, unit)


def ordinary_potentials():
    seed = json.loads((HERE.parent / "phase-patterns" / "seed367.json").read_text())
    assert len(set(map(tuple, seed))) == len(seed) == 367
    hit = {tuple(F(int((j-i) % 7 in (0, 2, 4))) for j in range(7)) for i in range(7)}
    hit.add((upper_fifth_root(F(367, 7**5)),) * 7)
    for coord in range(5):
        counts = [sum(word[coord] == j for word in seed) for j in range(7)]
        for sign in (-1, 1):
            for shift in range(7):
                hit.add(tuple(upper_fifth_root(F(counts[(sign*j+shift) % 7], 7**4))
                              for j in range(7)))
    return hit


def pilot_bounds(pair_capacity, pair_requirement):
    chart_loss = schedules.shared.linear((1, pair_capacity), (-1, pair_requirement))
    native, cost, free, overhead = [], [], [], []
    potentials = ordinary_potentials()
    for phase, fraction in (("weak", schedules.W), ("strong", schedules.S)):
        channel = schedules.pair_channel(phase)
        chart = ((0, 2, 4, 6),) if phase == "weak" else (0, 2, 4, (1, 3, 5), 6)
        if phase == "weak":
            assert all(channel[y] == channel[0] for y in (2, 4, 6))
        else:
            assert channel[1] == channel[3] == channel[5]
            assert all(channel[0][j]+channel[2][j] == 2*channel[4][j] for j in range(7))

        def output(row):
            return tuple(sum(row[i] * channel[i][j] for i in range(7)) for j in range(7))

        for mass, y in posterior_cells(phase, 2):
            z = output(y)
            native.append((fraction*mass, schedules.roots.chart_value(y, chart)))
            reference = tuple((1+7*p)/2 for p in z)
            normalizer = max(sum(p*h/d for p, h, d in zip(z, atom, reference)) for atom in potentials)
            tangent = schedules.shared.linear((1, schedules.rect.log_bounds(normalizer)),
                                               *[(p, schedules.rect.log_bounds(d))
                                                 for p, d in zip(z, reference)])
            cost.append((fraction*mass, tangent))
            if phase != "strong":
                continue
            a, b, w = y[0], y[2], y[4]
            if not (a+b and w):
                continue
            marked = a+b+w
            f = w/marked
            only_wild = list(y)
            only_wild[0], only_wild[2], only_wild[4] = 0, 0, marked
            only_spec = list(y)
            only_spec[0], only_spec[2], only_spec[4] = marked*a/(a+b), marked*b/(a+b), 0
            assert all(y[j] == f*only_wild[j]+(1-f)*only_spec[j] for j in range(7))

            def gain(whole, wild, spec):
                return schedules.shared.linear((1, schedules.roots.entropy(whole)),
                                                (-f, schedules.roots.entropy(wild)),
                                                (f-1, schedules.roots.entropy(spec)))

            free.append((fraction*mass, gain(z, output(only_wild), output(only_spec))))
            mixed_spec = tuple((a*channel[0][j]+b*channel[2][j])/(a+b) for j in range(7))
            mixed_marked = tuple(f*v+(1-f)*u for v,u in zip(channel[4], mixed_spec))
            overhead.append((fraction*mass*marked, gain(mixed_marked, channel[4], mixed_spec)))

    schedules.close(schedules.shared.linear(*native), pair_capacity)
    free_gain = schedules.shared.linear(*free)
    overhead_gain = schedules.shared.linear(*overhead)
    info_cap = schedules.plus(chart_loss, overhead_gain)
    before = schedules.plus(schedules.LOG7, schedules.shared.linear(*cost))
    after = schedules.plus(before, info_cap)
    word_cap = schedules.shared.linear((1, pair_capacity), (1, before), (1, overhead_gain),
                                       (-1, schedules.B))
    assert 0 < free_gain[0] < free_gain[1] < overhead_gain[0]
    assert after[1] < schedules.B[0] and word_cap[1] < pair_requirement[0]
    return {"sharp_neighbor_information_factor_at_zero_chart_loss": free_gain,
            "neighbor_information_factor_with_required_population": info_cap,
            "convex_hull_density_upper_times_seven_before_extra_labels": before,
            "refined_density_upper_times_seven_at_required_population": after,
            "method_population_ceiling_if_extension_density_reaches_cutoff": word_cap}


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
    result["extra_pilot_certificate_limits_at_two_schedules"] = {
        name: bracket(value) for name, value in pilot_bounds(pair_capacity, gamma[2]).items()}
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

