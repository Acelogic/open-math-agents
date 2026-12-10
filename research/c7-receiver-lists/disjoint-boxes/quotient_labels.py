"""Exact checks for unbalanced five-input labelings at the 53-to-33 dimensions."""
from fractions import Fraction
from itertools import combinations
import json


def independent_size(vertices, edges):
    for size in range(len(vertices), -1, -1):
        for subset in combinations(vertices, size):
            if all((a, b) not in edges for a, b in combinations(subset, 2)):
                return size
    raise AssertionError("The empty set is independent.")


def check_core_sizes():
    initial = Fraction(7**5, 392)
    hard_shapes = set()
    min_labels = {n: n for n in range(43, 50)}
    for n in min_labels:
        for isolated in range(n + 1):
            for interior in range(n - isolated + 1):
                # The fractional packing on the interior is at most half its order.
                if isolated + Fraction(interior, 2) < initial:
                    continue
                assert interior <= 12
                # Gyárfás, Sebő and Trotignon, Theorems 5.2 and 5.4.
                # On ten vertices the only possible gap of two is 2 C5,
                # whose fractional clique-cover gap is only one.
                gap = 1 if interior <= 10 else 2
                labels = (initial.numerator + initial.denominator - 1) // initial.denominator - gap
                min_labels[n] = min(min_labels[n], max(isolated, labels))
                if max(isolated, labels) == 41:
                    hard_shapes.add((n, isolated, interior, n-isolated-interior))
    assert all(min_labels[n] >= 42 for n in range(43, 49))
    assert min_labels[49] == 41
    assert hard_shapes == {(49, 37, 12, 0), (49, 38, 11, 0)}
    return sorted(hard_shapes)


def verify():
    # The exceptional 10-vertex graph is a pair of disjoint 5-cycles.
    cycles = {(min(o+i, o+(i+1)%5), max(o+i, o+(i+1)%5)) for o in (0,5) for i in range(5)}
    assert independent_size(range(10), cycles) == 4
    assert all(sum(i in e for e in cycles) == 2 for i in range(10))
    assert not any(all(e in cycles for e in combinations(t, 2)) for t in combinations(range(10), 3))
    shapes = check_core_sizes()
    # A 49-label model that attains only 41 mutually confusable labels.
    # Vertices 1,...,12 induce the 13-vertex Ramsey graph minus vertex zero.
    core = tuple(range(1, 13))
    edges = {(a,b) for a,b in combinations(core, 2) if (b-a)%13 in (1,5,8,12)}
    assert not any(all(e in edges for e in combinations(t, 2)) for t in combinations(core, 3))
    assert independent_size(core, edges) == 4
    sizes = [391]*37 + [195]*12
    assert sum(sizes) == 7**5 and max(2*195,391) == 391
    assert 37 + independent_size(core, edges) == 41
    upper = Fraction(33176673, 10**7)
    lower = Fraction(33176672, 10**7)
    def cubic(x):
        return x**3 + 7*x**2 - 49*x + 49
    assert cubic(lower)<0<cubic(upper)
    assert 343**10 * 42**83 * 41**17 > upper**360
    # At least 13 of even the smaller possible set of isolated labels
    # have size 391 or 392; at most one can have size at most 367.
    deficit = 43*392 - 7**5
    assert deficit == 49 and 37 - deficit//2 == 13 and 37 - deficit//25 == 36
    assert 43*390 < 7**5
    assert 7*112 - 2*391 == 2 and 7*112 - 2*392 == 0
    return {
        "raw_words_per_five_site_block": 7**5, "published_independence_bound": 392,
        "initial_fractional_clique_packing": str(Fraction(7**5,392)),
        "minimum_mutually_confusable_choices_up_to_48_labels": 42,
        "minimum_mutually_confusable_choices_up_to_49_labels": 41,
        "possible_41_choice_shapes_n_isolated_interior_zero": shapes,
        "minimum_five_site_fibers_with_at_least_391_words_in_a_41_choice_map": 13,
        "minimum_five_site_fibers_with_at_least_368_words_in_a_41_choice_map": 36,
        "necessary_number_h_of_41_choice_maps_at_the_target": "10*h > 17*t",
        "full_four_site_bands_per_axis_in_a_391_word_fiber_at_least": 5,
        "abstract_model": {"isolates":37,"core_vertices":12,"core_edges":len(edges),
                           "core_independence":4,"maximum_independent_raw_union_from_a_clique":391,
                           "maximum_mutually_confusable_labels":41,
                           "realization_by_a_five_site_partition":"unknown"},
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The verification requires assertions.")
    print(json.dumps(verify(), indent=2))
