"""Verify the path bounds and a common code with many partner profiles."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import shared_completion_labels as pairs

s = pairs.s
log = pairs.log
linear = pairs.linear
left_active, right_active = F(2, 25), F(13, 16)
step_probability = F(2, 3)
path_labels = F("1.001")


def intervals(values):
    return {k:s.rect.bracket(*v, digits=8) for k, v in values.items()}


def inputs():
    theta = pairs.theta_bounds()
    beta = tuple((7-t)/(2*t) for t in reversed(theta))
    lam = pairs.log_interval(*(1+(t-1)*pairs.P for t in theta))
    rows = pairs.marker_rows()
    phases = [(s.W, pairs.menus.site_rates("weak")), (s.S, pairs.menus.site_rates("strong"))]
    menu, info = [linear(*[(weight/2, rates[i]) for weight, rates in phases]) for i in (0, 1)]
    library = linear((1, s.B), (-1, info))
    per_word = linear((1, menu), (-1, info))
    gain = pairs.handle_gain(rows, theta, beta)
    mean = linear((1, library), (1, lam), (-1, pairs.log_interval(*theta)), (1, gain))
    return rows, beta, lam, menu, per_word, mean


def path_bounds(rows, beta, lam, menu, per_word, mean):
    odds = [i for i, r in enumerate(rows[1]) if rows[1].count(r) == 3]
    assert sorted(pairs.CYCLE[i] for i in odds) == [1, 3, 5]
    assert sum((i-j)%7 in (1, 6) for i in odds for j in odds) == 2
    mu = pairs.log_interval(*(1+2*pairs.P/(1+b) for b in reversed(beta)))
    strong_right = s.S/2
    profile = linear((1-strong_right, lam), (strong_right*F(3, 7), mu))
    common = linear((1, per_word), (8, mean), (-8, lam))
    repeats = linear((7, lam), (1, profile), (-8, mean))
    repeat_cutoff = linear((1, s.B), (F(1, 8), repeats))
    label_cutoff = linear((1, s.B), (F(1, 8), log(path_labels)), (-F(1, 8), common))
    single_edge_cutoff = linear((1, s.B), (1, log(pairs.LABELS)), (1, lam),
                                (-1, per_word), (-1, mean))
    # All geometric and prediction exclusions for one edge were independently
    # replayed with rational bounds in the preceding module.
    prior = pairs.replay()["exceptional_bases_by_event"]
    for event in ("small_far_left","small_far_strong_right","large_far","small_adjacent","predicted"):
        assert F(prior[event][1]) < F("3.31754")
    for value in (repeat_cutoff, label_cutoff, single_edge_cutoff):
        assert value[1] < log(F("3.31754"))[0]
    assert s.B[0] > log(F("3.31754"))[1]
    assert repeats[1] < 0 and common[0] > log(path_labels)[1]
    # A ninth step no longer clears the collision estimate with these handles.
    assert linear((8, lam), (1, profile), (-9, mean))[0] > 0
    weak_rate = linear((1, s.LOG7), (-F(4, 7), log(4)))
    fiber = linear((F(1, 2), s.B), (F(1, 32), weak_rate))
    packing = linear((1, s.B), (-1, fiber))
    alphabet = linear((strong_right, s.LOG7), (-strong_right*F(3, 7), log(3)))
    assert packing[1] < alphabet[0]
    complete_alphabet = linear((1, alphabet), (F(1, 32), weak_rate))
    complete_packing = linear((F(1, 2), s.B))
    heavy = linear((1, s.B), (-1, complete_alphabet))
    return intervals({"handle_mean":mean, "compressed_triple_norm":mu, "profile_operator_cap":profile,
                      "shared_label_threshold_for_eight_steps":common,
                      "repeated_profile_fraction_upper":repeats, "exception_from_repeated_profiles":repeat_cutoff,
                      "exception_from_few_path_labels":label_cutoff, "exception_from_few_edge_labels":single_edge_cutoff,
                      "roots_per_fixed_right_profile_upper":fiber, "required_profile_disjoint_paths":packing,
                      "number_of_balanced_right_profiles":alphabet,
                      "number_of_balanced_complete_right_boxes":complete_alphabet,
                      "required_distinct_complete_box_paths":complete_packing,
                      "required_distinct_beginnings_per_heavy_complete_box":heavy})


def dictionary_channel(rows):
    dictionaries = [pairs.two.A]+[tuple(tuple((v+j)%6 for v in word) for word in pairs.two.B6)
                                  for j in range(6)]
    fractions = [F(13, 48)]+[F(5, 48)]*6
    marker = dict(zip(pairs.CYCLE, (7*x for x in rows[1]), strict=True))
    joint = Counter()
    for words, fraction in zip(dictionaries, fractions, strict=True):
        raw = [tuple(pairs.CYCLE[i] for i in word) for word in words]
        # The same physical order is used in all blocks of this class.
        assert len({tuple(marker[i] for i in word) for word in raw}) == len(words)
        for i, x in enumerate(raw):
            for step, mass in [(0, 1-step_probability), (-1, step_probability/2), (1, step_probability/2)]:
                y = raw[(i+step)%len(raw)]
                for a, b in zip(x, y):
                    joint[a,b] += fraction*mass/(len(x)*len(raw))
    assert all(joint[i,j] == joint[j,i] for i in range(7) for j in range(7))
    marginal = {i:sum(joint[i,j] for j in range(7)) for i in range(7)}
    assert all(marginal[i]+(s.COARSER if i == 6 else 0) == F(1, 7) for i in range(7))
    # Rational off-diagonal weights. Repair the diagonal to impose both
    # endpoint marginals exactly, including the zero marker probability.
    amplitude = (214903, 17396, 0, 41062, 120201, 13899, 262742)
    def mark(i, j):
        z = amplitude[i]*amplitude[j]
        return F(z, 10**12+z)
    marked = {(i,j):v*mark(i,j) for (i,j),v in joint.items() if i != j}
    for i in range(7):
        marked[i,i] = marginal[i]*marker[i]-sum(marked.get((i,j),0) for j in range(7) if j != i)
    assert all(0 <= v <= joint[cell] and marked[cell[::-1]] == v for cell,v in marked.items())
    assert all(sum(marked.get((i,j),0) for i in range(7)) == marginal[j]*marker[j] for j in range(7))
    original = linear(*[(mass, s.binary(marker[i])) for i, mass in marginal.items()])
    coupled = linear(*[(v, s.binary(marked[i,j]/v)) for (i,j), v in joint.items() if v])
    factor = right_active*s.S/2
    edge_loss = linear((factor, original), (-factor, coupled))
    assert all(0 <= p/(1-right_active) < 1 for p in marker.values())
    idle = linear(*[(mass, s.binary(marker[i]/(1-right_active))) for i, mass in marginal.items()])
    path_loss = linear((s.S/2, original), (-(1-right_active)*s.S/2, idle))
    return edge_loss, path_loss


def fixed_right_box(root_rate):
    """Candidate density with one fixed right word and a partly free left half."""
    pin = s.COARSER
    left_schedule = {
        "weak":s.roots.pilots("weak"),
        "strong":[(pin, (F(0),)*6+(F(1),)),
                  (1-pin, (s.SIX/(1-pin),)*6+((s.SIX-pin)/(1-pin),))]
    }
    costs = []
    for tail in permutations(range(1, 7)):
        if tail[0] > tail[-1]:
            continue
        order = (0,)+tail
        terms = [(1, s.LOG7)]
        for phase, weight in (("weak", s.W), ("strong", s.S)):
            channel = s.pair_channel(phase)
            terms.append((3*weight/8, s.canonical_price(s.UNIFORM, order)))
            for mass, root in left_schedule[phase]:
                candidate = tuple(sum(root[i]*channel[i][j] for i in range(7)) for j in range(7))
                terms.append((mass*weight/8, s.canonical_price(candidate, order)))
            terms.extend((weight/14, s.canonical_price(tuple(row), order)) for row in channel)
        costs.append(linear(*terms))
    assert len(costs) == 360
    candidate = s.roots.minimum(costs)
    seed = linear((F(1, 5), log(367)))
    beginnings = linear((F(3, 8), seed), (F(1, 8), root_rate))
    assert candidate[0] > s.B[1] and beginnings[0] > log(F("1.7409"))[1]
    return {"individual_ordinary_cycles":len(costs),
            "growth_bases":intervals({"ordinary_candidate_density_times_seven":candidate,
                                      "full_completion_beginnings_with_one_right_word":beginnings})}


def construction(rows, menu, per_word):
    edge_loss, path_loss = dictionary_channel(rows)
    edge = linear((1, per_word), (-1, edge_loss))
    chain = linear((1, per_word), (-1, path_loss))
    assert edge[0] > log(pairs.LABELS)[1] and chain[0] > log(path_labels)[1]
    marginal = sum(rows[1])
    marginal_entropy = linear((s.S/2, s.binary(marginal)))
    assert marginal_entropy[0] > 2*menu[1]
    s.seed_slices()
    schedule = s.variant(s.COARSER, F(0))
    assert schedule["ordinary_candidate_times_seven"][0] > s.B[1]
    m7, m6 = (s.S/2)*F(13, 48)/7, (s.S/2)*F(5, 8)/8
    root_rate = schedule["exact_root_rate"]
    active_roots = linear((m7, log(7)), (m6, log(6)))
    left_fillers = linear(((1-left_active)/2, root_rate))
    right_roots = linear((right_active, active_roots), ((1-right_active)/2, root_rate))
    available = linear((1, left_fillers), (1, right_roots))
    population = linear((1, available), (left_active, active_roots))
    free = 1-s.COARSER
    ordinary = F(1, 7)/free
    pinned_letter = (F(1, 7)-s.COARSER)/free
    profile_type = [ordinary]*3+[3*ordinary,pinned_letter]
    assert sum(profile_type) == 1
    profile_space = linear((free*s.S/2, s.roots.entropy(profile_type)))
    assert available[0] > profile_space[1]
    weak_rate = linear((1, s.LOG7), (-F(4, 7), log(4)))
    required = linear((F(1, 2), s.B), (-F(1, 32), weak_rate))
    assert required[1] < profile_space[0] and profile_space[1] < s.B[0]/2
    max_per_profile = linear((1, population), (-1, profile_space))
    choice = linear((1, s.binary(step_probability)), (step_probability, s.LOG2))
    unit_degree = linear((m7+m6, choice))
    degree = linear((left_active+right_active, unit_degree))
    right_degree = linear((right_active, unit_degree))
    k7, k6 = [(left_active+right_active)*v*step_probability for v in (m7,m6)]
    adjacency = 6*k7+F(50, 9)*k6
    far = k7+F(10, 9)*k6
    far_left, far_right = [far*x/(left_active+right_active) for x in (left_active,right_active)]
    assert min(far_left,far_right)>pairs.WINDOW_FAR and far<pairs.FAR_MAX and adjacency>pairs.ADJ_MIN
    z = F(6, 5)
    sign = linear((1, log(pairs.LIST)), (-F(3, 4)*adjacency+F(14, 9)*k6, log(z)),
                  (k7, log((1+z**6)/2)), (k6, log((1+z**4)/2)))
    predicted_tuples = linear((1, sign), (1, per_word), (-1, edge))
    assert sign[1] < 0 and predicted_tuples[1] < 0
    assert degree[0] > log(pairs.PARTNERS)[1] and right_degree[0] > log(pairs.RAW_RIGHT)[1]
    return {"active_fractions_left_right":[str(left_active),str(right_active)],
            "source_step_probability":str(step_probability), "adjacent_fraction":str(adjacency),
            "far_fractions_left_strong_right":[str(far_left),str(far_right)],
            "single_box_construction":fixed_right_box(root_rate),
            "growth_bases":intervals({"roots_per_layer":population,
                "degree_between_layers":degree, "right_partner_profiles":right_degree,
                "simultaneous_rich_labels_on_an_edge":edge, "simultaneous_rich_labels_on_eight_steps":chain,
                "profile_disjoint_paths_in_one_code":profile_space, "left_filler_tags":left_fillers,
                "right_profiles_per_tag":right_roots, "tag_profile_incidences":available,
                "displayed_roots_per_profile_upper":max_per_profile,
                "predicted_fraction_per_list":sign,
                "predicted_edge_label_tuple_fraction_upper":predicted_tuples,
                "root_schedule_capacity":schedule["exact_root_rate"],
                "candidate_density_times_seven":schedule["ordinary_candidate_times_seven"]})}


def replay():
    rows, beta, lam, menu, per_word, mean = inputs()
    return {"steps":8, "vertices":9, "shared_path_labels_required":str(path_labels),
            "necessary":path_bounds(rows, beta, lam, menu, per_word, mean),
            "construction":construction(rows, menu, per_word)}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
