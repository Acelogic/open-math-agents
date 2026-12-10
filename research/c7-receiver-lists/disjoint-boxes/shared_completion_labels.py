"""Exact rate bounds for pairs of seven-cycle roots sharing retained labels."""
import json
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import completion_library_menus as menus
import two_ended_completion_words as two

s = menus.s
linear = s.shared.linear
log = s.rect.log_bounds
CYCLE = (0, 5, 2, 3, 1, 4, 6)
HANDLES = ((2550, 2595, 2589, 2588, 2591, 2577, 2516),
           (4185, 375, 0, 860, 426, 2626, 5412))
P = F(1, 100)
ADJ_MIN, FAR_MIN, FAR_MAX = F(1, 125), F(3, 500), F(1, 20)
LABELS, PARTNERS, LIST = F("1.0083"), F("1.055"), F("1.0004")
WINDOW_FAR = F(3, 1000)
RAW_RIGHT, RIGHT_PROFILES = F("1.024"), F("1.005")


def theta_bounds():
    def polynomial(t):
        c = t/(7-t)
        return 8*c**3-4*c**2-4*c+1
    lo, hi = F("3.31766"), F("3.31767")
    assert polynomial(lo) < 0 < polynomial(hi) and lo/(7-lo) > F(4, 5)
    for _ in range(70):
        mid = (lo+hi)/2
        if polynomial(mid) < 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def log_interval(lo, hi):
    assert 0 < lo <= hi
    return log(lo)[0], log(hi)[1]


def sqrt_bounds(value):
    scale = 10**18
    k = isqrt(value.numerator * scale**2 // value.denominator)
    lo, hi = F(k, scale), F(k+1, scale)
    assert lo*lo <= value < hi*hi
    return lo, hi


def marker_rows():
    cells, _ = menus.halves.phase_tables("strong")
    one = [sum(row[3][i]*menus.SIGNAL.get(tuple(sorted(j)), 0) for j, row in cells.items())
           for i in CYCLE]
    assert sorted(CYCLE) == list(range(7)) and all(0 <= x < F(1, 7) for x in one)
    return [[F(1, 7)-x for x in one], one]


def handle_gain(rows, theta, beta):
    assert s.S == F(15, 16)
    stationary = log_interval(P+(1-P)/theta[1], P+(1-P)/theta[0])
    terms = []
    for row, v in zip(rows, HANDLES, strict=True):
        mass = sum(row)
        # G v in the selected cycle order. Both the entries and the norm
        # square v^T G v increase in the positive adjacent entry of G.
        images = [[P*sum(v)+(1-P)*(v[i]+b*(v[(i-1)%7]+v[(i+1)%7]))
                   for i in range(7)] for b in beta]
        norms = [sum(x*y for x, y in zip(v, image)) for image in images]
        overlaps = [log_interval(a, b) for a, b in zip(*images)]
        terms.extend((s.S*x, bound) for x, bound in zip(row, overlaps))
        terms.extend([(-s.S*mass/2, log_interval(*norms)), (-s.S*mass/2, stationary)])
    return linear(*terms)


def independent_affinity_cost(rows):
    marker = [7*x for x in rows[1]]
    terms = []
    for x in marker:
        for y in marker:
            first = sqrt_bounds(x*y)
            second = sqrt_bounds((1-x)*(1-y))
            coeff = log_interval(first[0]+second[0], first[1]+second[1])
            terms.append((-s.S/(2*49), coeff))
    return linear(*terms)


def two_right_words(rows, labels_per_root):
    # The left dictionaries supply the regular graph. The two endpoint roles
    # each use a fixed right word and differ on a prescribed fraction of sites.
    cycles = two.verify_dictionaries()
    weak, strong = two.charts()
    states = cycles + [frozenset(combinations(group, 2)) for group, in weak]
    states += [frozenset([two.edge(a, w), two.edge(b, w), *combinations(other, 2)])
               for a, b, w, other, _ in strong]
    dictionaries = [two.A] + [tuple(tuple((v+j)%6 for v in word) for word in two.B6)
                              for j in range(6)]
    frequencies = [F(13, 48)] + [F(5, 48)]*6
    pin = s.COARSER
    assert pin == F(5, 48) and sum(frequencies)+pin == 1
    raw = [pin*int(i == 6) for i in range(7)]
    adjacent = distant = extra_adjacent = F(0)
    for alphabet, fraction in zip(dictionaries, frequencies, strict=True):
        k, width = len(alphabet), len(alphabet[0])
        mapped = [tuple(CYCLE[i] for i in word) for word in alphabet]
        histogram = Counter(i for word in mapped for i in word)
        for i in range(7):
            raw[i] += fraction*histogram[i]/(k*width)
        for x, y in combinations(mapped, 2):
            changed = {two.edge(i, j) for i, j in zip(x, y) if i != j}
            assert all(not changed <= state for state in states)
        mass = (s.S/2)*fraction/(width*k*3)
        for t, word in enumerate(alphabet):
            changes = [[(y-x)%7 for x, y in zip(word, alphabet[(t+h)%k])] for h in (-1, 1)]
            common = [i for i in range(6) if all(z[i] in (1, 6) for z in changes)]
            assert len(common) == (6 if k == 7 else 4)
            assert all(changes[0][i]+changes[1][i] == 7 for i in common)
            for diff in changes:
                adjacent += mass*sum(v in (1, 6) for v in diff)
                distant += mass*sum(v not in (0, 1, 6) for v in diff)
                if k == 6:
                    assert sum(diff[i] in (1, 6) for i in range(6) if i not in common) == 1
                    extra_adjacent += mass*sum(v in (1, 6) for v in diff[6:])
    assert raw == [F(1, 7)]*7
    m7, m6 = (s.S/2)*frequencies[0]/7, (s.S/2)*sum(frequencies[1:])/8
    k7, k6 = 2*m7/3, 2*m6/3
    assert extra_adjacent == 5*k6/9
    assert adjacent == 6*k7+5*k6+extra_adjacent > ADJ_MIN
    moves = F(1, 250)
    assert WINDOW_FAR < distant == k7+10*k6/9 and WINDOW_FAR < moves
    assert FAR_MIN < distant+moves < FAR_MAX
    # Exchange raw 1 and 2 on marked-phase right halves, in equal numbers.
    i, j = CYCLE.index(1), CYCLE.index(2)
    assert (i-j)%7 not in (0, 1, 6)
    r = 7*rows[1][i]
    assert r == F(151, 156000) and rows[1][j] == 0
    sampled_fraction = moves/2 / (s.S/14)
    survive = F("0.9989")
    assert 1-r/(1-sampled_fraction) > survive
    shared = linear((1, labels_per_root), (moves, log(survive)))
    assert shared[0] > log(LABELS)[1]
    cost = linear((-moves/2, log(1-r)))
    assert cost[1] < F("0.000002")
    # Two distinct pattern headers can have the same root and signal headers.
    cells, _ = menus.halves.phase_tables("strong")
    header_cell = [(j, raw[0]*(1-menus.SIGNAL.get(tuple(sorted(j)), 0)))
                   for j, (_, _, _, raw, _) in cells.items()]
    assert len({j for j, mass in header_cell if mass > 0}) >= 2
    z = F(6, 5)
    covered = linear((1, log(LIST)), (-F(3, 4)*adjacent+k6+extra_adjacent, log(z)),
                     (k7, log((1+z**6)/2)), (k6, log((1+z**4)/2)))
    population = linear((m7, log(7)), (m6, log(6)))
    degree = linear((m7+m6, log(3)))
    assert covered[1] < 0 and degree[0] > log(PARTNERS)[1]
    # This is the established candidate density for all roots of this same
    # native schedule, including the common roots in each of the two halves.
    s.seed_slices()
    candidate = s.variant(pin, F(0))["ordinary_candidate_times_seven"]
    assert candidate[0] > s.B[1]
    return {"states":len(states), "dictionaries":len(dictionaries),
            "adjacent_fraction":str(adjacent), "left_far_fraction":str(distant),
            "strong_right_far_fraction":str(moves), "total_far_fraction":str(distant+moves),
            "right_words":2, "right_marker_profiles":2,
            "adjacent_flag_fraction":str(extra_adjacent),
            "growth_bases":{k:s.rect.bracket(*v, digits=8) for k, v in
                            [("endpoint_population", population), ("degree", degree),
                             ("predicted_fraction_upper", covered), ("shared_rich_labels_lower", shared),
                             ("ordinary_candidate_density_times_seven", candidate)]}}


def replay():
    theta = theta_bounds()
    beta = tuple((7-t)/(2*t) for t in reversed(theta))
    def adjacent(p):
        return tuple(p+(1-p)*b for b in beta)
    def multiplier(p):
        return log_interval(*(1+(t-1)*p for t in theta))

    phases = [(s.W, menus.site_rates("weak")), (s.S, menus.site_rates("strong"))]
    menu, information = [linear(*[(w/2, rates[i]) for w, rates in phases]) for i in (0, 1)]
    library = linear((1, s.B), (-1, information))
    labels_per_root = linear((1, menu), (-1, information))
    rows = marker_rows()
    gain = handle_gain(rows, theta, beta)
    spectrum = multiplier(P)
    handle = linear((1, spectrum), (-1, log_interval(*theta)), (1, gain))
    library_mean = linear((1, library), (1, handle))
    shared_limit = linear((1, labels_per_root), (1, library_mean), (-1, spectrum))

    lower, upper = F(1, 250), F(1, 40)
    assert 0 < lower < P < upper < 1
    adj = log_interval(*adjacent(P))
    small_window = linear((1, adj), (-1, log_interval(*adjacent(lower))), (1, multiplier(lower)))
    def window_cost(fraction):
        return linear((fraction, small_window), (1-fraction, spectrum),
                      (WINDOW_FAR, log(P/lower)))
    large_far = linear((FAR_MAX, log(P/upper)), (1, multiplier(upper)))
    small_adj = linear((1, log(1+2*P)), (ADJ_MIN, log(2)), (ADJ_MIN, adj))
    assert 2*adjacent(P)[0] > 1
    assert adjacent(P)[1]**4 < F(3, 4)**3 * F(1, 4)
    predicted = log(LIST*(1+2*P))
    few_partners = linear((1, log(PARTNERS)), (ADJ_MIN, adj), (FAR_MIN, log(P)))
    right_fibers = linear((1, log(RAW_RIGHT)), (F(1, 2), spectrum), (WINDOW_FAR, log(P)))
    marker = [7*x for x in rows[1]]
    singletons = sum(marker.count(x) == 1 for x in marker)
    assert singletons == 4
    pinned = (s.S/2)*F(singletons, 7)
    profile_fibers = linear((1, log(RIGHT_PROFILES)), (1-pinned, spectrum))
    # Upper rates for the same subset from each term of the finite energy bound.
    exceptional = {name:linear((1, s.B), (1, bound), (-1, library_mean))
                   for name, bound in [("small_far_left", window_cost(F(1, 2))),
                                       ("small_far_strong_right", window_cost(s.S/2)), ("large_far", large_far),
                                       ("small_adjacent", small_adj), ("predicted", predicted),
                                       ("few_partners", few_partners), ("few_right_words", right_fibers),
                                       ("few_right_profiles", profile_fibers)]}
    exceptional["few_shared_labels"] = linear((1, s.B), (1, log(LABELS)), (-1, shared_limit))
    population = tuple(max(v[i] for v in exceptional.values()) for i in (0, 1))
    assert population[1] < log(F("3.31754"))[0] < s.B[0]
    random_overlap = linear((2, labels_per_root), (-1, menu))
    assert random_overlap[1] < log(LABELS)[0] < shared_limit[0]
    cost_limit = linear((1, labels_per_root), (-1, log(LABELS)))
    independent = independent_affinity_cost(rows)
    assert cost_limit[1] < F("0.00098") < F("0.00279") < independent[0]
    rates = {"cutoff":s.B, "menu_size":menu, "labels_per_root":labels_per_root,
             "independent_label_subset_overlap":random_overlap, "balanced_handle_gain":gain,
             "weighted_mean_per_root_label":library_mean, "shared_label_threshold":shared_limit,
             "exceptional_population_upper":population}
    def digits(bounds):
        scale = 10**9
        low, high = bounds
        return [str(F((low*scale).__floor__(), scale)), str(F((high*scale).__ceil__(), scale))]
    return {"cycle_in_raw_symbols":CYCLE, "handle_coefficients_in_cycle_order":HANDLES,
            "soft_kernel_parameter":str(P), "far_comparisons":[str(lower), str(upper)],
            "adjacent_fraction_above":str(ADJ_MIN), "far_fraction_open_interval":[str(FAR_MIN),str(FAR_MAX)],
            "partners_per_good_root":str(PARTNERS), "shared_labels_per_retained_pair":str(LABELS),
            "far_fraction_above_in_each_of_left_and_strong_right":str(WINDOW_FAR),
            "distinct_right_words_per_good_root":str(RAW_RIGHT),
            "distinct_right_marker_profiles_per_good_root":str(RIGHT_PROFILES),
            "strong_marker_given_raw_in_cycle_order":[str(7*x) for x in rows[1]],
            "affinity_cost_in_nats_per_physical_site":{"forced_pair_upper_interval":digits(cost_limit),
                                                      "independent_raw_pair_interval":digits(independent)},
            "growth_bases":{k:s.rect.bracket(*v, digits=8) for k,v in rates.items()},
            "exceptional_bases_by_event":{k:s.rect.bracket(*v, digits=8) for k,v in exceptional.items()},
            "two_right_word_construction":two_right_words(rows, labels_per_root)}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
