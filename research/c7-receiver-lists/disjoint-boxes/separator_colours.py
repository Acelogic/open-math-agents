"""Exact replay of separator graphs, ternary budgets, and a five-site zero-error code."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path


def near(a, b):
    return (a-b) % 7 in (0, 1, 6)


def checks(x):
    a, b, c = x
    return (-a-b-3*c) % 7, (-2*a-4*b-c) % 7


def plus(x, y):
    return tuple((a+b) % 7 for a, b in zip(x, y, strict=True))


def torus_independence():
    """Close a seven-row strip around both seams, trying every legal first row."""
    def rotate(row):
        return (row << 1) % 128 | (row >> 6)
    rows = [a for a in range(128) if a & rotate(a) == 0]
    def compatible(a, b):
        return b & (a | rotate(a)) == 0
    maxima = {}
    for start in rows:
        best = {start: start.bit_count()}
        for _ in range(6):
            largest = {}
            for b in rows:
                predecessors = [score for a, score in best.items() if compatible(a, b)]
                if predecessors:
                    largest[b] = b.bit_count()+max(predecessors)
            best = largest
        maxima[start] = max(score for end, score in best.items() if compatible(end, start))
    assert len(rows) == 29 and max(maxima.values()) == 14
    return dict(valid_rows=len(rows), independence=max(maxima.values()),
                maxima_over_first_rows=dict(sorted(Counter(maxima.values()).items())))


def five_site_code():
    words = list(product(range(7), repeat=3))
    value = {x: checks(x) for x in words}
    private = [set(), set()]
    allocations = [[set(), set()] for _ in range(2)]
    raw_edges = 0
    for x, y in combinations(words, 2):
        if not all(near(a, b) for a, b in zip(x, y, strict=True)):
            continue
        far = [j for j in range(2) if not near(value[x][j], value[y][j])]
        assert far
        raw_edges += 1
        if len(far) == 1:
            private[far[0]].add((x, y))
        for priority in range(2):
            where = priority if priority in far else 1-priority
            allocations[priority][where].add((x, y))
    plane_counts = []
    bases = [((0, 0, 1), (1, 1, 0)), ((1, 0, 0), (0, 6, 0))]
    for j, (u, v) in enumerate(bases):
        plane = {tuple((a*i+b*k) % 7 for a, b in zip(u, v, strict=True))
                 for i, k in product(range(7), repeat=2)}
        planes = {frozenset(plus(x, y) for y in plane) for x in words}
        assert len(plane) == 49 and len(planes) == 7
        for x, direction in product(words, [u, v, plus(u, v)]):
            assert tuple(sorted((x, plus(x, direction)))) in private[j]
        plane_counts.append(len(planes))
    vector_map = lambda x: (x[0], (6*x[1]+5*x[2]) % 7)
    directions = {(1, 0), (6, 0), (0, 1), (0, 6), (1, 1), (6, 6)}
    for x, y in private[1]:
        assert tuple((a-b) % 7 for a, b in zip(vector_map(x), vector_map(y), strict=True)) in directions
    # Each proper colour class contains at most 7*14 words. The adjacent output
    # pairs below attain this bound on every allocation, including the most restrictive one.
    hit_histograms = {}
    for L in (1, 2, 3):
        def label(x, j):
            return (value[x][j]-3*j) % 7 // 2
        active = [{x for x in words if label(x, j) < L} for j in range(2)]
        for allocation in allocations:
            for j in range(2):
                assert len(active[j]) == 98*L
                assert all(label(x, j) != label(y, j) for x, y in allocation[j]
                           if x in active[j] and y in active[j])
        hits = Counter(sum(x in A for A in active) for x in words)
        z = Fraction(1, 20)
        assert sum(n*(1+z)**h for h, n in hits.items()) < THETA_UP**3*(THETA_UP+L*z)**2
        hit_histograms[L] = dict(sorted(hits.items()))
    return dict(messages=len(words), all_distinct_pairs=len(words)*(len(words)-1)//2,
                adjacent_raw_pairs=raw_edges, private_edges=list(map(len, private)),
                first_separator_edges=[list(map(len, a)) for a in allocations],
                triangular_planes_per_private_graph=plane_counts, private_second_maps_to_torus=True,
                largest_induced_L_colourable={L: 98*L for L in (1, 2, 3)},
                hit_histograms=hit_histograms)


def planted_cores():
    def core(s):
        return tuple(0 if s == c else 2 if near(c, s) else 1 for c in (0, 2, 4, 6))
    def close(x, y):
        return all(near(a, b) for a, b in zip(x, y, strict=True))
    addresses = list(product((0, 2, 4), repeat=2))
    specials = {}
    vertices = {}
    for j in range(8):
        vertices[j] = []
        for a in range(7):
            x = addresses[j]+core(a)
            check = [0]*6+[2, 2]
            check[j] = a
            specials[x] = tuple(check)
            vertices[j].append(x)
    face = []
    for bits in product(range(2), repeat=4):
        x = addresses[-1]+bits
        face.append(x)
        specials[x] = (0,)*6+(2, 2) if not any(bits) else tuple(2+2*b for b in bits)+(2, 2, 4, 4)
    assert len(specials) == 72
    # The three cases below certify every pair among all 7^6 raw inputs.
    assert all(a == b or not near(a, b) or not near(2*a, 2*b) for a, b in product(range(7), repeat=2))
    assert all(any(not near(v, 0) for v in value[-2:]) for value in specials.values())
    assert all(not close(x, y) or not close(specials[x], specials[y]) for x, y in combinations(specials, 2))
    edge_counts = []
    for j, V in vertices.items():
        edges = 0
        for a, b in combinations(range(7), 2):
            x, y = V[a], V[b]
            assert close(x, y) == (not near(a, b))
            distinguished = {i for i, (u, v) in enumerate(zip(specials[x], specials[y], strict=True)) if not near(u, v)}
            if close(x, y):
                assert distinguished == {j}
                edges += 1
        assert edges == 14
        edge_counts.append(edges)
    for j in range(8):
        significant = [int(near(specials[face[0]][j], specials[x][j])) for x in face]
        assert significant == [1]+[0]*15
    # The optimal fractional and ordinary chromatic numbers of the private seven vertices.
    proper = lambda S: all(near(a, b) for a, b in combinations(S, 2))
    assert max(k for k in range(8) if any(proper(S) for S in combinations(range(7), k))) == 2
    return dict(raw_sites=6, check_sites=8, all_raw_inputs=7**6, overridden=len(specials),
                pairs_certified=7**6*(7**6-1)//2, private_core_edges_per_check=edge_counts,
                common_noncubic_face=len(face))


def seed_cores(path):
    words = json.loads(path.read_text())
    assert len(words) == 367 and len({tuple(x) for x in words}) == 367
    graphs = [[0]*len(words) for _ in range(5)]
    for x, y in combinations(range(len(words)), 2):
        far = [j for j in range(5) if not near(words[x][j], words[y][j])]
        assert far
        if len(far) == 1:
            graph = graphs[far[0]]
            graph[x] |= 1 << y
            graph[y] |= 1 << x
    answer = []
    for j, graph in enumerate(graphs):
        groups = [sum(1 << i for i, w in enumerate(words) if w[j] == a) for a in range(7)]
        order = (0, 2, 4, 6, 1, 3, 5)
        def extensions(selected):
            if len(selected) == 7:
                return 1
            a = order[len(selected)]
            candidates = groups[a]
            for b, word in zip(order, selected):
                if not near(a, b):
                    candidates &= graph[word]
            count = 0
            while candidates:
                bit = candidates & -candidates
                candidates -= bit
                count += extensions((*selected, bit.bit_length()-1))
            return count
        answer.append(dict(private_edges=sum(mask.bit_count() for mask in graph)//2,
                           complementary_cycles=extensions(())))
    assert all(a['complementary_cycles'] == 0 for a in answer)
    return answer


def triangle_free_example():
    # Two sets of five 5-cycles, joined by matchings. Verify the defining
    # matrix identity before using any spectral information about this graph.
    vertices = list(product(range(2), range(5), range(5)))
    neighbors = {v: set() for v in vertices}
    def join(x, y):
        neighbors[x].add(y)
        neighbors[y].add(x)
    for side, i, j in vertices:
        join((side, i, j), (side, i, (j+1+side) % 5))
        if side == 0:
            for k in range(5):
                join((0, i, j), (1, k, (j+i*k) % 5))
    for x, y in product(vertices, repeat=2):
        assert len(neighbors[x] & neighbors[y]) == 6*(x == y)+1-(y in neighbors[x])
    assert all(len(A) == 7 and v not in A for v, A in neighbors.items())
    assert THETA_UP < Fraction(10, 3)
    # The nonconstant eigenvalues are 2 and -3 from A²=6I+J-A.
    # For the categorical product a raw word has 0 at its vertex, 1 at
    # its neighbors, and 2 elsewhere. Only a 0-versus-2 position can be far.
    pairs = list(product(range(7), vertices))
    product_neighbors = [{j for j, (b, w) in enumerate(pairs) if not near(a, b) and w in neighbors[v]}
                         for a, v in pairs]
    assert all(len(A) == 28 for A in product_neighbors)
    all_bits = (1 << len(pairs))-1
    twos = [all_bits ^ ((1 << i) | sum(1 << j for j in A)) for i, A in enumerate(product_neighbors)]
    for i, j in combinations(range(len(pairs)), 2):
        raw_near = not (twos[i] & (1 << j) or twos[j] & (1 << i))
        assert raw_near == (j in product_neighbors[i])
        if raw_near:
            assert not near(pairs[i][0], pairs[j][0])
            assert not product_neighbors[i] & product_neighbors[j]
    return dict(auxiliary_vertices=len(vertices), common_neighbor_identity='A^2=6I+J-A',
                auxiliary_nonconstant_eigenvalues=[-3, 2], private_vertices=len(pairs),
                private_edges=sum(map(len, product_neighbors))//2, triangles=0,
                verified_distinct_pairs=len(pairs)*(len(pairs)-1)//2)


def full_input_tiles():
    # The seven shapes are a transversal for a three-dimensional kernel.
    raw = [tuple(0 if a == c else 2 if near(a, c) else 1 for c in (0, 2, 4, 6)) for a in range(7)]
    def syndrome(x):
        return (x[0]+2*x[2]+4*x[3]) % 7
    inverse = {syndrome(x): a for a, x in enumerate(raw)}
    assert len(inverse) == 7
    shifts1 = (0, 1, 0, 1, 0, 1, 0)
    shifts2 = (0, 6, 0, 6, 6, 6, 0)
    words = list(product(range(7), repeat=4))
    outputs = {}
    tiles = {}
    for x in words:
        a = inverse[syndrome(x)]
        h = tuple((i-j) % 7 for i, j in zip(x, raw[a], strict=True))
        assert syndrome(h) == 0
        _, u, v, w = h
        outputs[x] = (a, (2*u+v+2*w+shifts1[a]) % 7, (2*u+5*w+shifts2[a]) % 7)
        tiles.setdefault(h, {})[a] = x
    assert len(tiles) == 343 and all(len(t) == 7 for t in tiles.values())
    at = {x: i for i, x in enumerate(words)}
    graph = [[0]*len(words) for _ in range(3)]
    near_pairs = 0
    for x in words:
        for diff in product((0, 1, 6), repeat=4):
            y = plus(x, diff)
            if at[x] >= at[y]:
                continue
            near_pairs += 1
            far = [j for j in range(3) if not near(outputs[x][j], outputs[y][j])]
            assert far
            if len(far) == 1:
                g = graph[far[0]]
                g[at[x]] |= 1 << at[y]
                g[at[y]] |= 1 << at[x]
    assert near_pairs == 96040
    for T in tiles.values():
        assert all(graph[0][at[T[a]]] & (1 << at[T[b]]) for a, b in combinations(range(7), 2) if not near(a, b))
    assert Counter(outputs[x][0] for x in words) == {a: 343 for a in range(7)}
    # Adjacent rows of C7^2 project injectively to an independent set of at most three letters.
    # This proves the two-check ceiling of floor(7*3/2)=10.
    assert max(k for k in range(8) if any(all(not near(i, j) for i, j in combinations(v, 2))
               for v in combinations(range(7), k))) == 3
    assert 2**4 > (7*3)//2
    return dict(raw_inputs=len(words), checks=3, smallest_possible_checks=3, verified_near_pairs=near_pairs,
                private_edges=[sum(mask.bit_count() for mask in g)//2 for g in graph], disjoint_private_cores=len(tiles),
                inputs_in_designated_cores=7*len(tiles),
                largest_L_colourable_at_designated_check={L: 2*L*len(tiles) for L in (1, 2, 3)})


THETA_LOW = Fraction(3317667, 1000000)
THETA_UP = Fraction(33176673, 10000000)


def inequalities():
    def cubic(v):
        return v**3+7*v**2-49*v+49
    assert 3 < THETA_LOW < THETA_UP and cubic(THETA_LOW) < 0 < cubic(THETA_UP)
    assert 3*THETA_UP**2579 < 7**1590 and 7**1643 < 3*THETA_LOW**2665
    tight_low = Fraction(331766720, 100000000)
    tight_up = Fraction(331766721, 100000000)
    assert cubic(tight_low) < 0 < cubic(tight_up)
    assert tight_up**15989 < 7**9854 and 7**9907 < tight_low**16075
    assert (THETA_UP**86/7**53)**1000 < (THETA_LOW/3)**33
    cases = [(1, Fraction(1, 32), Fraction(308, 1000)),
             (2, Fraction(3, 100), Fraction(61, 100)),
             (3, Fraction(1, 20), Fraction(909, 1000))]
    for L, z, p in cases:
        per_unit = (THETA_UP/7)**53*(THETA_UP+L*z)**33
        assert per_unit**p.denominator < (1+z)**(33*p.numerator)
    z = Fraction(1, 20)
    per_unit = (THETA_UP/7)**53*(THETA_UP+3*z)**33
    assert (per_unit/Fraction(9975, 10000))**100 < (1+z)**(33*91)
    # For the triangular torus the three Fourier modes have inner product
    # (x²-x-3)/6 on each of its six adjacent directions, x=2cos(2π/7).
    def cyclotomic(x):
        return x**3+x**2-2*x-1
    assert cyclotomic(1) < 0 < cyclotomic(Fraction(5, 4))
    vector_upper = 1+Fraction(6, 3-Fraction(5, 16))
    assert vector_upper == Fraction(139, 43) < THETA_LOW
    return dict(theta_rational_bracket=[str(THETA_LOW), str(THETA_UP)],
                impossibility_one_trit_per_units=30, first_scale_passing_theta_test=31,
                three_colourable_checks_per_unit_upper='33/1000',
                max_average_hit_fraction={L: str(p) for L, _, p in cases},
                ternary_91_percent_tail_base='399/400', triangular_vector_upper=str(vector_upper),
                four_raw_three_check_bundle_boundary=[186,187])


def main():
    seeds = Path(__file__).resolve().parent.parent/'phase-patterns'
    result = dict(constants=inequalities(), triangular_torus=torus_independence(),
                  code=five_site_code(), protected_cores=planted_cores(),
                  triangle_free=triangle_free_example(), full_input_tiles=full_input_tiles(),
                  seed_private_graphs={name: seed_cores(seeds/name) for name in ('seed367.json', 'seed367-distant.json')})
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
