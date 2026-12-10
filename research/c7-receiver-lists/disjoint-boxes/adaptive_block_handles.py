"""Exact replay for the split and joint vector tests on seven rotations."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import one_edge_repair as repair

letters = tuple(range(7))
rotations = tuple(tuple((i+j) % 7 for j in letters) for i in letters)


def partitions(values):
    if not values:
        yield ()
        return
    first, *rest = values
    for blocks in partitions(rest):
        yield ((first,), *blocks)
        for i, block in enumerate(blocks):
            yield (*blocks[:i], (first, *block), *blocks[i+1:])


def rotation_partitions():
    pieces = {}
    for k in range(1, 8):
        for piece in combinations(letters, k):
            selected = [tuple(x[j] for j in piece) for x in rotations]
            assert len(set(selected)) == 7
            edges = {(i,j) for i,j in combinations(letters, 2)
                     if all(repair.near(a,b) for a,b in zip(selected[i], selected[j]))}
            assert edges == {(i,j) for i,j in combinations(letters, 2) if repair.near(i,j)}
            assert all(tuple(sorted(((i-1) % 7, (i+1) % 7))) not in edges for i in letters)
            pieces[piece] = edges
    layouts = list(partitions(letters))
    normalized = {tuple(sorted(blocks)) for blocks in layouts}
    assert len(layouts) == len(normalized) == 877
    split = [parts for parts in layouts if len(parts) > 1]
    for parts in split:
        for block in parts:
            assert len(pieces[block]) == 7
    consecutive = sum(all(max(block)-min(block)+1 == len(block) for block in parts) for parts in split)
    assert consecutive == 63
    return {"nonempty_pieces": len(pieces), "all_partitions": len(layouts),
            "split_partitions": len(split), "consecutive_split_partitions": consecutive}


def score_certificates():
    edges = [set((i, (i+1) % 7)) for i in letters]
    independent = [set(vertices) for k in range(8) for vertices in combinations(letters, k)
                   if all(not edge.issubset(vertices) for edge in edges)]
    assert max(map(len, independent)) == 3
    assert all(sum(F(1, 2) for edge in edges if i in edge) == 1 for i in letters)
    assert all(len(code & edge) <= 1 for code in independent for edge in edges)
    # Rational points in the unit disk test two-piece Bessel contraction,
    # including equality when both pieces choose the same direction.
    pairs = {(F(0),F(0)), (F(1),F(0)), (F(0),F(1))}
    for v in range(1, 9):
        for u in range(v+1):
            x, y = F(v*v-u*u, v*v+u*u), F(2*u*v, v*v+u*u)
            for s in (F(1, 2), F(1)):
                pairs.add((s*x, s*y))
    bound = max(a*c+b*d for (a,b),(c,d) in product(pairs, repeat=2))
    assert all(a*a+b*b <= 1 for a,b in pairs) and bound == 1
    # On an edge-test bin the projected words for the two endpoints
    # share one basis vector. Every other projected word gets its own.
    for edge in edges:
        classes = tuple(7 if i in edge else i for i in letters)
        for i,j in combinations(letters, 2):
            assert classes[i] != classes[j] or repair.near(i,j)
        assert max(sum(x == y for y in classes) for x in classes) == 2
    square_words = set(product(letters, repeat=2))
    square_tests = [set(product(e,f)) for e,f in product(edges, repeat=2)]
    for support in square_tests:
        assert len(support) == 4
        assert all(all(repair.near(a,b) for a,b in zip(x,y)) for x,y in combinations(support,2))
    assert all(sum(F(1,4) for support in square_tests if x in support) == 1 for x in square_words)
    return {"ordinary_independent_subsets":len(independent), "independence_number":3,
            "rational_neighbor_pairs_checked":len(pairs)**2, "largest_two_piece_neighbor_sum":str(bound),
            "split_dual_word_weight":"1/2", "split_primal_edge_weight":"1/2",
            "exact_split_certificate_cost":str(F(len(edges),2)),
            "two_rotation_blocks":{"words":len(square_words), "edge_product_tests":len(square_tests),
                                   "exact_single_coordinate_cost":str(F(len(square_tests),4))}}


def boundary_checks():
    cases = 0
    largest = 0
    for m, sites in ((4, 3), (5, 2)):
        n = m*sites
        for mask in range(1 << (n-1)):
            cuts = [0, *(j for j in range(1,n) if mask >> (j-1) & 1), n]
            intervals = [range(a,b) for a,b in zip(cuts,cuts[1:])]
            width = max(map(len, intervals))
            if width >= m:
                continue
            crossing = {x for block in intervals if block[0]//m != block[-1]//m for x in block}
            for site in range(sites):
                dropped = len(crossing & set(range(site*m,(site+1)*m)))
                assert dropped <= 2*(width-1)
                largest = max(largest, dropped)
            cases += 1
    return {"layouts_checked":cases, "largest_number_of_omitted_sites_in_one_block":largest}


def replay():
    theta = repair.shared.theta_bounds()
    assert F(3) < theta[0] < theta[1] < F(7, 2)
    logtheta = repair.shared.log_interval(*theta)
    logpath = repair.linear((F(4,7), repair.log(4)), (F(3,7), repair.log(3)))
    frame = repair.linear((1, logpath), (-1, logtheta))
    density = F(1,100)
    mixed_path = repair.linear((1-density, logpath), (density/7, repair.log(7)))
    mixed_gain = repair.linear((density/7, repair.log(F(7,2))), (-density/7, logtheta))
    assert mixed_gain[0] > 0 and mixed_path[1] < logpath[0]
    assert frame[0] > 0
    return {"rotation":rotation_partitions(), "score_cover":score_certificates(),
            "crossing_intervals":boundary_checks(),
            "joint_cost":repair.fixed_point_bounds(theta),
            "split_to_joint_ratio":repair.fixed_point_bounds((F(7,2)/theta[1], F(7,2)/theta[0])),
            "full_rate_frame_growth":repair.s.rect.bracket(*frame, digits=8),
            "one_percent_rotation_sites":{
                "mixed_path_growth":repair.s.rect.bracket(*mixed_path, digits=8),
                "split_to_joint_growth_lower_bound":repair.s.rect.bracket(*mixed_gain, digits=8)}}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
