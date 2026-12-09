"""Exact binary fitting-matrix bounds for the two seven-cycle products."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json


def members(mask):
    while mask:
        bit = mask & -mask
        mask -= bit
        yield bit.bit_length()-1


def maximal_cliques(adjacency):
    """Bron–Kerbosch with pivoting on a finite simple graph."""
    def visit(chosen, possible, excluded):
        if not possible | excluded:
            yield chosen
            return
        pivot = max(members(possible | excluded),
                    key=lambda v: (adjacency[v] & possible).bit_count())
        for v in members(possible & ~adjacency[pivot]):
            bit = 1 << v
            yield from visit(chosen | bit, possible & adjacency[v], excluded & adjacency[v])
            possible &= ~bit
            excluded |= bit
    return list(visit(0, (1 << len(adjacency))-1, 0))


def binary_dot(x, y):
    return (x & y).bit_count() % 2


def type_bound(rank):
    types = [(a, b) for a, b in product(range(1, 1 << rank), repeat=2) if binary_dot(a, b)]
    adjacency = [sum(1 << j for j, (c, d) in enumerate(types)
                     if (a, b) != (c, d) and (binary_dot(a, d) or binary_dot(c, b)))
                 for a, b in types]
    cliques = maximal_cliques(adjacency)
    incidence = [sum(1 << j for j, c in enumerate(cliques) if c >> i & 1)
                 for i in range(len(types))]
    visited = 0

    def add(levels, mask):
        one, two, three, four = levels
        return one | mask, two | (one & mask), three | (two & mask), four | (three & mask)

    def feasible(remaining, levels, need, max_copies):
        nonlocal visited
        visited += 1
        if need == 0:
            return True
        options = []
        for v in remaining:
            mask = incidence[v]
            cap = max_copies
            for level in range(4, 4-max_copies, -1):
                if mask & levels[level-1]:
                    cap = 4-level
                    break
            if cap:
                options.append((v, cap))
        available = sum(c for _, c in options)
        if available < need:
            return False
        for index, (v, cap) in enumerate(options):
            tail = [w for w, _ in options[index+1:]]
            extended = levels
            for copies in range(1, min(need, cap)+1):
                extended = add(extended, incidence[v])
                if need-copies <= available-cap and feasible(tail, extended, need-copies, max_copies):
                    return True
            available -= cap
            if available < need:
                break
        return False

    # Restricting a larger fitting matrix preserves the representation. To
    # exclude orders above 4r it suffices to exclude exactly 4r+1 vertices.
    target = 4*rank+1
    for pivot, mask in enumerate(incidence):
        remaining = [v for v in range(len(types)) if v != pivot]
        levels = (0, 0, 0, 0)
        for max_copies in range(1, 5):
            levels = add(levels, mask)
            assert not feasible(remaining, levels, target-max_copies, max_copies)
    return dict(types=len(types), maximal_type_cliques_by_size=dict(Counter(c.bit_count() for c in cliques)),
                excluded_order=target, states=visited)


def graph_products():
    words = list(product(range(7), repeat=2))
    result = {}
    for name in ('strong', 'disjunctive'):
        def adjacent(x, y):
            d = [(i-j) % 7 for i, j in zip(x, y)]
            if name == 'strong':
                return x != y and all(v in (0, 1, 6) for v in d)
            return any(v in (1, 6) for v in d)
        adjacency = [sum(1 << j for j, y in enumerate(words) if adjacent(x, y)) for x in words]
        cliques = maximal_cliques(adjacency)
        assert max(c.bit_count() for c in cliques) == 4
        blocks = [{(a+i, j) for i, j in product(range(2), repeat=2)} for a in (0, 2, 4)]
        assert len(set.union(*blocks)) == 12
        assert all(adjacent(x, y) for block in blocks for x in block for y in block if x != y)
        result[name] = dict(clique_number=4, maximal_cliques_by_size=dict(Counter(c.bit_count() for c in cliques)),
                            sharp_patch_sizes=[4, 8, 12])
    return result


if __name__ == '__main__':
    # A maximum matching in the collision graph for t prescribed pair tests
    # leaves an independent subset of this density at most.
    assert Fraction(10579, 1000)*Fraction(33176673, 10**7)**84 < Fraction(193, 200)*7**53
    print(json.dumps(dict(binary_types={r:type_bound(r) for r in (1, 2, 3)},
                          seven_cycle_products=graph_products(), uncovered_fraction_base='193/200'),
                     indent=2, sort_keys=True))
