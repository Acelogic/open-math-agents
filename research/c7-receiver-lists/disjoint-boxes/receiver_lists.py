"""Replay the receiver-list counts and repair-color bounds for the seven-cycle."""

import hashlib
import itertools
import json
from collections import Counter
from fractions import Fraction
from math import comb, factorial
from pathlib import Path


HERE = Path(__file__).resolve().parent
LETTERS = range(7)


def receivers(word):
    return itertools.product(*[((a-1) % 7, a) for a in word])


def compatible(x, y):
    return all((a-b) % 7 in (0, 1, 6) for a, b in zip(x, y, strict=True))


def scalar_counts():
    observed = {}
    for k in range(2, 7):
        edge = {tuple((a+b) % 7 for b in bits)
                for a in LETTERS for bits in itertools.product(range(2), repeat=k)}
        anchored = sum(row[0] == 0 for row in edge)
        assert len(edge) == 7*anchored and anchored == 2**k-1
        observed[k] = anchored
    return observed


def small_encoder():
    # Fourteen raw color classes, paired into seven check colors. Each pair
    # gets distinct secondary labels, giving an explicit proper repair.
    raw = list(itertools.product(LETTERS, repeat=2))
    proper = {x: (x[0]+2*x[1]) % 7 for x in raw}
    assert all(proper[x] != proper[y] for x, y in itertools.combinations(raw, 2)
               if compatible(x, y))
    def labels(x):
        layer = int(x[0] >= 3)
        primary = (3*proper[x]+2*layer) % 7
        return primary, layer
    # The seven check pairs (c,2c) are a zero-error palette.
    words = [x+(labels(x)[0], 2*labels(x)[0] % 7) for x in raw]
    occupancy = Counter(z for w in words for z in receivers(w))
    histogram = Counter(occupancy.values())
    histogram[0] = 7**4-len(occupancy)
    assert sum(histogram.values()) == 7**4
    pairs = [(x, y) for x, y in itertools.combinations(words, 2) if compatible(x, y)]
    assert pairs and all(labels(x[:2])[1] != labels(y[:2])[1] for x, y in pairs)
    overlap = sum(2**sum(a == b for a, b in zip(x, y, strict=True)) for x, y in pairs)
    assert overlap == sum(number*comb(j, 2) for j, number in histogram.items())
    for x in words:
        shared = sum(2**sum(a == b for a, b in zip(x, y, strict=True))
                     for y in words if x != y and compatible(x, y))
        assert shared == sum(occupancy[z]-1 for z in receivers(x))
    # Every clique fits a receiver cube. A raw two-site cube contains at
    # most four words, so enumerating these subsets exhausts the cliques.
    cliques = set()
    for a in itertools.product(LETTERS, repeat=2):
        candidates = [w for w in words if a in receivers(w[:2])]
        for k in range(1, 5):
            cliques.update(group for group in itertools.combinations(candidates, k)
                           if all(compatible(x, y) for x, y in itertools.combinations(group, 2)))
    assert max(map(len, cliques)) == max(histogram) == 2
    return dict(raw_inputs=len(raw), received_words=7**4, list_histogram=dict(sorted(histogram.items())),
                conflicting_pairs=len(pairs), pair_receiver_incidences=overlap, exact_repair_colors=2)


def seed_coefficients(k, n, size):
    uniform = Fraction(2**k-1, 7**(k-1))**n
    return [uniform, *[Fraction(1, size**(h-1)) *
                       Fraction(2**(k-h+1)-1, 7**(k-h))**n for h in range(1, k+1)]]


def check_hash_extensions():
    words = [(0, 0), (1, 0), (0, 1), (1, 1), (2, 2)]
    edges = {frozenset(group) for group in itertools.combinations(range(len(words)), 3)
             if all(compatible(words[i], words[j]) for i, j in itertools.combinations(group, 2))}
    palette, load_limit = 3, 4
    counts = {}
    for n in range(len(words)+1):
        for domain in itertools.combinations(range(len(words)), n):
            subset = frozenset(domain)
            good = 0
            for values in itertools.product(range(palette), repeat=n):
                assignment = dict(zip(domain, values, strict=True))
                if max(Counter(values).values(), default=0) > load_limit:
                    continue
                if any(len({assignment[i] for i in edge}) == 1 for edge in edges if edge <= subset):
                    continue
                good += 1
            counts[subset] = good
            for x in domain:
                # An unsaturated color is either a good extension or witnesses
                # a forbidden triple containing x. Certificates may overlap.
                loss = sum(palette*counts[subset-edge] for edge in edges if x in edge and edge <= subset)
                assert Fraction(palette, 2)*counts[subset-{x}] <= good+loss
    return dict(vertices=len(words), forbidden_triples=len(edges), partial_domains=len(counts),
                full_admissible_hashes=counts[frozenset(range(len(words)))],
                palette=palette, maximum_bucket_load=load_limit)


def punctured_matchings():
    raw = list(itertools.product(LETTERS, repeat=2))
    checks = {x: tuple(2*a % 7 for a in x) for x in raw}
    pairs = [(x, y) for x, y in itertools.combinations(raw, 2) if compatible(x, y)]
    assert all(not compatible(checks[x], checks[y]) for x, y in pairs)
    edge_sets = []
    outcomes = []
    for dropped in (0, 1):
        kept = 1-dropped
        edges = [(x, y) for x, y in pairs if compatible((checks[x][kept],), (checks[y][kept],))]
        used = set()
        matching = []
        for x, y in edges:
            if x not in used and y not in used:
                used.update((x, y))
                matching.append((x, y))
        assert all(x in used or y in used for x, y in edges)
        assert len(matching) == 21 and len(raw)-len(used) == 7
        assert all(not compatible((checks[x][dropped],), (checks[y][dropped],)) for x, y in matching)
        edge_sets.append(set(edges))
        outcomes.append(dict(erased_check=dropped, possible_edges=len(edges),
                             matching_edges=len(matching), unmatched_inputs=len(raw)-len(used)))
    assert edge_sets[0].isdisjoint(edge_sets[1])
    return outcomes


def adaptive_masks():
    # All assignments of the retained sites are checked on a nonlinear full map.
    raw = list(itertools.product(LETTERS, repeat=2))
    outputs = {x: ((2*x[0]+x[1]) % 7, (x[0]*x[1]+3*x[1]) % 7, (2*x[1]) % 7) for x in raw}
    masks = [frozenset(i for i in range(3) if bits & (1 << i)) for bits in range(8)]
    costs = {x: {} for x in raw}
    for x in raw:
        neighbors = [y for y in raw if y != x and compatible(x, y)]
        for mask in masks:
            costs[x][mask] = sum(all((outputs[x][i]-outputs[y][i]) % 7 in (0, 1, 6) for i in mask)
                                 for y in neighbors)
    chosen = {x: min((m for m in masks if len(m) <= 1),
                     key=lambda m: (costs[x][m], -len(m), tuple(sorted(m)))) for x in raw}
    cutoff = 3
    exceptional = {x for x in raw if costs[x][chosen[x]] < cutoff}
    assert len({chosen[x] for x in exceptional}) >= 2
    theta_upper = Fraction(331767, 100000)
    mask_count = Counter(frozenset(i for i, digit in enumerate(b) if digit) for b in
                         itertools.product(range(16), repeat=3))
    assert all(mask_count[m] == 15**len(m) for m in masks)
    observed = 0
    for mask, count in mask_count.items():
        group = [x for x in exceptional if chosen[x] <= mask]
        assert all(costs[x][mask] < cutoff for x in group)
        assert len(group) <= cutoff*theta_upper**(2+len(mask))
        observed += count*len(group)
    expected = sum(15**len(chosen[x])*16**(3-len(chosen[x])) for x in exceptional)
    assert observed == expected
    assert sum(count*theta_upper**len(mask) for mask, count in mask_count.items()) == (1+15*theta_upper)**3
    return dict(inputs=len(raw), check_sites=3, mask_labels=sum(mask_count.values()),
                selected_at_most=1, neighbor_cutoff=cutoff, eligible_inputs=len(exceptional),
                different_chosen_subsets=len({chosen[x] for x in exceptional}),
                selected_input_mask_incidences=observed)


def mixed_block_projection():
    # The 343-word linear seed already used in ANCHOR-PROFILES supplies two
    # unrestricted global checks. Add one local check to a two-input block.
    def global_checks(x):
        a, b, c = x
        return ((-a-b-3*c) % 7, (-2*a-4*b-c) % 7)
    def local_first(x):
        return x+((x[0]+x[1]) % 7,)
    raw = list(itertools.product(LETTERS, repeat=3))
    first = list(itertools.product(LETTERS, repeat=2))
    clique = [(0, 0), (0, 1), (1, 0)]
    assert all(compatible(local_first(x), local_first(y)) for x, y in itertools.combinations(clique, 2))
    modes = {'first': {'fixed': first[:1], 'pair_or_clique': clique, 'whole': first},
             'second': {'fixed': [(0,)], 'pair_or_clique': [(0,), (1,)], 'whole': [(z,) for z in LETTERS]}}
    reports = []
    for ma, mb in itertools.product(modes['first'], modes['second']):
        output = []
        for x, y in itertools.product(modes['first'][ma], modes['second'][mb]):
            kept = (local_first(x) if ma == 'whole' else ())+(y if mb == 'whole' else ())
            output.append(kept+global_checks(x+y))
        assert len(set(output)) == len(output)
        assert all(not compatible(x, y) for x, y in itertools.combinations(output, 2))
        reports.append(dict(first=ma, second=mb, independent_projected_words=len(output),
                            retained_sites=len(output[0])))
    supports = Counter()
    long_singletons = Counter()
    for d in itertools.product((0, 1, -1), repeat=3):
        support = tuple(j for j, v in enumerate(global_checks(d)) if v not in (0, 1, 6))
        supports[support] += 1
        if len(support) == 1 and all(d):
            long_singletons[support] += 1
    assert supports == {(): 1, (0,): 10, (1,): 8, (0, 1): 8}
    assert long_singletons == {(0,): 4, (1,): 2}
    assert len(raw) == 343 and all(not compatible(global_checks(x), global_checks(y))
                                  for x, y in itertools.combinations(raw, 2) if compatible(x, y))
    return dict(mixed_restrictions=reports, full_linear_inputs=len(raw), single_check_supports=[10, 8],
                support_on_both_checks=8, singleton_supports_with_three_raw_changes=[4, 2])


def audit_seed(name):
    path = HERE.parent / 'phase-patterns' / name
    data = path.read_bytes()
    words = list(map(tuple, json.loads(data)))
    n, size = 5, 367
    assert len(words) == len(set(words)) == size
    assert all(len(w) == n and set(w) <= set(LETTERS) for w in words)
    assert all(not compatible(x, y) for x, y in itertools.combinations(words, 2))
    cert_sizes = Counter()
    for x in words:
        supports = {sum(1 << j for j in range(n) if (x[j]-y[j]) % 7 not in (0, 1, 6))
                    for y in words if x != y}
        cert_sizes[min(mask.bit_count() for mask in range(2**n) if all(mask & s for s in supports))] += 1
    assert cert_sizes == {5: 367}
    # In inclusion-exclusion each coordinate uses a singleton or an edge.
    # Check the actual seed occupancy for every one of the 32 subbox shapes.
    by_dimension = {}
    for shape in itertools.product(range(2), repeat=n):
        used = Counter(z for w in words for z in itertools.product(
            *[((a-1) % 7, a) if is_edge else (a,) for a, is_edge in zip(w, shape, strict=True)]))
        assert max(used.values()) == 1 and len(used) == size*2**sum(shape)
        by_dimension[sum(shape)] = len(used)
    for k in range(2, 19):
        coefficients = seed_coefficients(k, n, size)
        assert coefficients[0] == coefficients[1]
        assert min(coefficients) == min(coefficients[0], coefficients[-1])
        for x in (Fraction(0), Fraction(1, 5), Fraction(1, 2), Fraction(4, 5), Fraction(1)):
            mixture = sum(comb(k, h)*x**h*(1-x)**(k-h)*c for h, c in enumerate(coefficients))
            incidence = Fraction(0)
            for j, used in by_dimension.items():
                base = (1-x)*2**j/7**n
                incidence += (-1)**(n-j)*comb(n, j)*(
                    (7**n-used)*base**k + used*(base+x/size)**k)
            assert mixture == incidence and mixture >= min(coefficients[0], coefficients[-1])
    return dict(sha256=hashlib.sha256(data).hexdigest(), words=size, local_certificate_sizes=dict(cert_sizes),
                occupied_subboxes_per_shape=dict(sorted(by_dimension.items())), checked_list_sizes=[1, 17])


def arithmetic():
    v = 2**14-1
    assert v**86 < 7**(13*33) and v**159 < 7**(13*61)
    assert (2**13-1)**86 > 7**(12*33) and 2**14 < factorial(13)
    theta_upper = Fraction(331767, 100000)
    growth = Fraction(10001, 10000)
    assert (theta_upper*growth)**159 < 7**98
    assert Fraction(1327, 400)**86 < 7**53 < Fraction(331766, 100000)**86
    assert 4**14*7**13 < 3**13*factorial(13)*v
    assert 53*98 == 5194 and 33*98 == 61*53+1 == 3234 and 159*53 == 8427
    assert Fraction(100001, 100000)**9 < growth and 200000 < 2**18
    assert sum(Fraction(comb(7000, j), 10000**j) for j in range(4)) > 2
    assert 7*617*5194 < 6*450*8427
    assert Fraction(331766, 100000) / (7-Fraction(331766, 100000)) > Fraction(9, 10)
    assert 10*100004**2000 < 9*100010**2000 and 8427*2001 > 8428*2000
    keep = Fraction(15, 16)
    width = Fraction(100015, 100000)
    assert sum(comb(5500, j)*Fraction(13, 100000)**j for j in range(4)) > 2
    assert Fraction(100001, 100000)*Fraction(100013, 100000) < width
    assert 18*5500 < 100000 and width**5300 > 2
    moment = (width*theta_upper/7)**53*(1+keep*(theta_upper-1))**33
    assert moment**25 < Fraction(99, 100)**25*keep**(17*33)
    assert theta_upper**73 < 7**45 and theta_upper**25 < 2**47 and theta_upper**1754 < 7**1081
    assert Fraction(33176673, 10000000)**589 < 7**363
    small_blocks = 0
    for n in range(1, 86):
        for a in range(n+1):
            surplus = 13*a-8*n
            if surplus > 0:
                assert 73*a >= 45*n and 7**a > theta_upper**n
                if surplus <= 5:
                    assert theta_upper**(5*surplus) < 2**47
                else:
                    assert 37*a >= 23*n
                small_blocks += 1
    # Count tuples through one entire raw color class, while limiting how
    # many classes can receive the same check word. Reserve one check for H3.
    size = 45
    v = 2**(size+1)-1
    assert (331767*v)**265 < 100000**265*367**(33*size)
    assert (2**45-1)**265*367**53 > 367**(33*44)
    margins = {}
    for t in range(1, 6):
        d = 53*t
        blocks, remainder = divmod(33*t-1, 5)
        r = 367**blocks*3**remainder
        margins[t] = (factorial(size)*r**size*100000**d) // (6*3**size*(331767*v)**d)
        assert margins[t] >= 1
    return dict(target=dict(raw=53, checks=33, guaranteed_list=13),
                above_lovasz=dict(raw=98, checks=61, guaranteed_list=13,
                                  chromatic_growth_per_transmitted_site_strictly_above="10001/10000"),
                puncture=dict(raw=5194, checks=3234, erased=1, retained=8427,
                              raw_distance_strictly_above="floor(d/100000)",
                              unmatched_fraction_at_most="(10001/10000)^(-retained/7)"),
                adaptive_checks=dict(maximum_fraction_retained="17/25", raw_distance=">floor(d/100000)",
                                     surviving_neighbors_at_least="2^(t/100)",
                                     exceptional_fraction_at_most="2*(99/100)^t"),
                separated_blocks=dict(small_block_max_sites=85, positive_surplus_cases=small_blocks,
                                      necessary_if_all_small="5*t <= 25*k + 7*g",
                                      minimum_large_sites="589*(5*t-25*k-7*g)/35"),
                optimal_repair_exponent=dict(guaranteed_list=45, initial_margin_floors=margins,
                                            seed_rate_estimate_fails_at=44))


def main():
    report = dict(arithmetic=arithmetic(), rooted_scalar_tuples=scalar_counts(),
                  small_encoder=small_encoder(), hash_extension_counts=check_hash_extensions(),
                  actual_punctured_matchings=punctured_matchings(), adaptive_masks=adaptive_masks(),
                  mixed_block_projection=mixed_block_projection(),
                  seeds={name: audit_seed(name) for name in ('seed367.json', 'seed367-distant.json')})
    print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
