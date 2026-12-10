"""Replay the finite certificates and directed rate estimates for edge repair."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import shared_completion_labels as shared

s = shared.s
log = s.rect.log_bounds
linear = s.shared.linear
SYMBOLS = range(7)
EDGES = tuple(frozenset((i, (i+1) % 7)) for i in SYMBOLS)
EXTREME = frozenset((0, 1, 5, 6))
TEMPLATES = (EXTREME,) + EDGES[1:5]


def near(a, b):
    return (a-b) % 7 in (0, 1, 6)


def fixed_point_bounds(interval, digits=8):
    scale = 10**digits
    lo, hi = interval
    first = (lo*scale).__floor__()
    last = (hi*scale).__ceil__()
    def render(v):
        return f"{v//scale}.{v%scale:0{digits}d}"
    return [render(first), render(last)]


def bits(interval):
    values = [a/b for a in interval for b in s.LOG2]
    return fixed_point_bounds((min(values), max(values)))


def check_path_and_windows():
    path_weights = [F(1, 4), F(1, 12), F(1, 6), F(1, 6), F(1, 12), F(1, 4)]
    assert sum(path_weights) == 1
    for x in SYMBOLS:
        hits = sum(p for edge, p in zip(EDGES, path_weights) if x in edge)
        assert hits == (F(1, 4) if x % 2 == 0 else F(1, 3))
    letter = {(0, 0): 0, (0, 1): 1, (1, 0): 6, (1, 1): 5}
    for u, v, a, b in product(range(2), repeat=4):
        assert near(letter[u, a], letter[v, b]) == (u == v or not (a or b))
    # A uniform ordinary edge, grouped by template. The extreme window
    # has two inner letters with mass 1/3 and two outer ones with mass 1/6.
    law = Counter()
    for i, edge in enumerate(EDGES):
        group = 0 if i in (0, 5, 6) else i
        for x in edge:
            law[group, x] += F(1, 14)
    assert all(sum(law[t, x] for t in range(5)) == F(1, 7) for x in SYMBOLS)
    pr = [sum(law[t, x] for x in SYMBOLS) for t in range(5)]
    assert pr == [F(3, 7)] + [F(1, 7)]*4
    assert [law[0, x]/pr[0] for x in (0, 6, 1, 5)] == [F(1, 3)]*2+[F(1, 6)]*2
    conditional = linear(*[(pr[t], s.roots.entropy([law[t, x]/pr[t] for x in SYMBOLS]))
                           for t in range(5)])
    extreme_capacity = linear((pr[0], s.binary(F(1, 3))))
    s.close(linear((1, conditional), (-1, extreme_capacity)), s.LOG2)


def check_rotation():
    words = [tuple((i+j) % 7 for j in SYMBOLS) for i in SYMBOLS]
    assert all(sorted(word) == list(SYMBOLS) for word in words)
    pairs = []
    for i, j in combinations(SYMBOLS, 2):
        x, y = words[i], words[j]
        close = all(near(a, b) for a, b in zip(x, y))
        assert close == near(i, j)
        if close:
            assert {frozenset((a, b)) for a, b in zip(x, y)} == set(EDGES)
            pairs.append((i, j))
    assert len(pairs) == 7
    assert not any(all(c[i] != c[j] for i, j in pairs) for c in product(range(2), repeat=7))
    assert all((i % 2 if i < 6 else 2) != (j % 2 if j < 6 else 2) for i, j in pairs)
    max_window = 0
    for picks in product(range(5), repeat=7):
        compatible = [i for i, word in enumerate(words)
                      if all(x in TEMPLATES[t] for x, t in zip(word, picks))]
        max_window = max(max_window, len(compatible))
    assert max_window == 2 and len(words) == 7
    # The template obtained from a particular adjacent pair contains both.
    assert all(any(x in t and y in t for t in TEMPLATES) for x, y in zip(words[0], words[1]))
    return {"balanced_words": len(words), "ordinary_conflict_edges": len(pairs),
            "global_colors": 3, "templates_checked": 5**7, "largest_template": max_window}


def check_small_grid():
    # Two receiver maps on a 2 by 2 grid. Check every ordinary edge
    # observation against the product of its one-site list bounds.
    path_color = tuple(x % 2 for x in SYMBOLS)
    list_color = (0, 0, 1, 1, 0, 1, 1)
    sites = list(product(range(2), repeat=2))
    def record(word):
        values = [0]*9
        for (i, j), x in zip(sites, word):
            values[3*i+j+1] ^= path_color[x]
            values[3*(i+1)+j] ^= list_color[x]
        return tuple(values)
    records = {w: record(w) for w in product(SYMBOLS, repeat=4)}
    loads = [max(Counter(list_color[x] for x in edge).values()) for edge in EDGES]
    peak = 0
    for edges in product(SYMBOLS, repeat=4):
        counts = Counter(records[w] for w in product(*(EDGES[j] for j in edges)))
        peak = max(peak, max(counts.values()))
        bound = 1
        for j in edges:
            bound *= loads[j]
        assert max(counts.values()) <= bound
        if 6 not in edges:
            assert max(counts.values()) == 1
    assert peak > 1
    # For the PSD one-site Gram matrix with adjacent entry 1/2,
    # every list bin has operator norm 3/2 (it induces disjoint edges
    # and isolated vertices). Check the entire four-site record using
    # an integer row-sum certificate, in units of 1/16.
    for tag in set(list_color):
        alphabet = [x for x in SYMBOLS if list_color[x] == tag]
        assert max(sum(1 for y in alphabet if x != y and near(x, y)) for x in alphabet) == 1
    peak_gram = 0
    for word, tag in records.items():
        choices = [[(x, 2), ((x+1) % 7, 1), ((x-1) % 7, 1)] for x in word]
        total = 0
        for branch in product(*choices):
            other = tuple(y for y, _ in branch)
            if records[other] == tag:
                weight = 1
                for _, factor in branch:
                    weight *= factor
                total += weight
        peak_gram = max(peak_gram, total)
    assert F(peak_gram, 16) <= F(3, 2)**4
    return {"raw_arrays": len(records), "checksum_records": len(set(records.values())),
            "ordinary_output_strings": 7**4, "largest_observed_list": peak,
            "largest_ordinary_gram_row_sum": str(F(peak_gram, 16)),
            "tensor_operator_ceiling": str(F(3, 2)**4)}


def rates():
    s.seed_slices()
    path = linear((F(4, 7), log(4)), (F(3, 7), log(3)))
    theta = shared.log_interval(*shared.theta_bounds())
    seed = s.times(F(1, 5), log(367))
    repair = linear((1, path), (-1, theta))
    seed_repair = linear((1, path), (-1, seed))
    list_rate = linear((1, path), (-1, log(F(7, 2))))
    mismatch = linear((1, log(F(7, 2))), (-1, theta))
    typical = linear((F(1, 2), s.LOG2), (-F(1, 2), s.binary(F(3, 7))))
    parity = linear((F(2, 7), s.LOG2), (-1, repair))
    sparse_parity = linear((F(2, 7), s.LOG2), (-1, list_rate))
    s.close(linear((1, list_rate), (1, mismatch)), repair)
    s.close(s.times(2, typical), list_rate)
    assert 0 < typical[0] < list_rate[0] < repair[0] < seed_repair[0]
    assert mismatch[0] > 0 and parity[0] > 0
    return {"multiplicative_bases": {k: s.rect.bracket(*v, digits=8) for k, v in {
                "balanced_path": path, "theta": theta, "minimum_clique_load": list_rate,
                "minimum_spectral_load": repair, "known_seed_repair_upper": seed_repair,
                "spectral_to_clique_ratio": mismatch, "necessary_parity_schedules": parity,
                "parity_schedules_at_optimal_clique_load": sparse_parity}.items()},
            "bits_per_raw_site": {k: bits(v) for k, v in {
                "strict_gap_threshold": repair, "known_seed_repair_upper": seed_repair,
                "minimum_clique_load": list_rate, "best_single_template_repair_bound": list_rate,
                "typical_single_template": typical, "spectral_to_clique_gap": mismatch,
                "parity_schedule_requirement_at_threshold": parity,
                "rotation_example_global_to_local_lower": s.times(F(1, 7), mismatch)}.items()}}


if __name__ == "__main__":
    check_path_and_windows()
    print(json.dumps({"rates": rates(), "rotation": check_rotation(),
                      "finite_list_grid": check_small_grid()}, indent=2))
