"""Check a product-channel moment inequality by exact bounds on two simplices."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import lcm, prod

from complementary_pattern_halves import phase_tables

P, Q = 80, 196
RATIO = F(Q, P)
RADIUS = F(1, 96)
VARIANCE = F(3, 8)
SCALE = 10**12
DYADIC = 2**64


def ceil_div(x, y):
    return -(-x // y)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def determinant(matrix):
    indices = range(len(matrix))
    total = 0
    for perm in permutations(indices):
        inversions = sum(perm[i] > perm[j] for i, j in combinations(indices, 2))
        total += (-1)**inversions * prod(matrix[i][perm[i]] for i in indices)
    return total


def exact_channel(phase, merge_marked=False):
    cells, _ = phase_tables(phase)
    mass = {}
    for weight, _, _, _, fine in cells.values():
        row = tuple(x / weight for x in fine)
        if merge_marked:
            assert phase == "strong"
            row = (row[0]+row[1], row[2], row[3])
        mass[row] = mass.get(row, 0) + weight
    rows, prior = tuple(mass), tuple(mass.values())
    stationary = tuple(sum(w * row[i] for row, w in mass.items()) for i in range(len(rows[0])))
    assert sum(prior) == 1 and all(sum(row) == 1 for row in rows)
    assert all(x > 0 for x in stationary)

    return rows, prior, stationary


def check_center(rows, prior, stationary, order, radius, variance):
    # Second-moment contraction on centered functions, by the principal minor test.
    indices = range(len(stationary))
    gap = [[variance * (stationary[i] * (i == j) - stationary[i] * stationary[j])
            - sum(w * row[i] * row[j] for row, w in zip(rows, prior))
            + stationary[i] * stationary[j] for j in indices] for i in indices]
    for k in range(1, len(stationary)+1):
        for subset in combinations(indices, k):
            assert determinant([[gap[i][j] for j in subset] for i in subset]) >= 0
    coefficient = F(order-1, P-1) * (variance + (1-variance) * radius**2)
    assert coefficient**P * ((1+radius)/(1-radius))**(order-1) < 1


def integer_data(probabilities):
    den = lcm(*(x.denominator for x in probabilities))
    return tuple(int(x*den) for x in probabilities), den


def ceil_root_ratio(numer, denom, degree, guess):
    """Least integer whose degree-th power is at least numer/denom.

    The floating-point guess only starts the search. Both comparisons are integral.
    """
    value = max(0, int(guess))
    while value**degree * denom < numer:
        value += 1
    while value and (value-1)**degree * denom >= numer:
        value -= 1
    return value


def verify_phase(phase, order=Q, radius=RADIUS, variance=VARIANCE, merge_marked=False):
    rows, prior, stationary = exact_channel(phase, merge_marked)
    check_center(rows, prior, stationary, order, radius, variance)
    dimension = len(stationary)
    weights, prior_den = integer_data(prior)
    rho, rho_den = integer_data(stationary)
    channel = tuple(integer_data(row) for row in rows)
    distance_unit = lcm(*rho)
    metric = [distance_unit // x for x in rho]
    pairs = tuple(combinations(range(dimension), 2))
    power_scale = SCALE**(P-2)
    root_scale = SCALE**P
    ratio = F(order, P)
    a, b = ratio.numerator, ratio.denominator
    outer_scale = SCALE**(a-b)
    nodes = near = tangent = deepest = 0

    @lru_cache(maxsize=16384)
    def center_root(column_total, i):
        # The simplex uses barycentric x_i = stationary_i * t_i.
        num, den = column_total * rho_den, dimension * DYADIC * rho[i]
        return ceil_root_ratio(num * root_scale, den, P, SCALE * (num/den)**(1/P))

    @lru_cache(maxsize=32768)
    def outer_power(value):
        return ceil_root_ratio(value**a, outer_scale, b, SCALE * (value/SCALE)**(a/b))

    def tangent_covers(vertices):
        columns = tuple(map(sum, zip(*vertices)))
        assert min(columns) > 0
        roots = tuple(center_root(total, i) for i, total in enumerate(columns))
        powers = [ceil_div(ceil_div(dot(w, roots), den)**(P-1), power_scale)
                  for w, den in channel]
        for vertex in vertices:
            coordinates = [ceil_div(dimension * g * x, total)
                           for g, x, total in zip(roots, vertex, columns)]
            score = 0
            for pi, (w, den), power in zip(weights, channel, powers):
                linear = ceil_div(dot(w, coordinates), den)
                score += pi * outer_power(ceil_div(power * linear, SCALE))
            if score > prior_den * SCALE:
                return False
        return True

    def in_center(vertex):
        return all(abs(x*rho_den - DYADIC*m) * radius.denominator
                   <= DYADIC*m*radius.numerator for x, m in zip(vertex, rho))

    def squared_distance(u, v):
        return sum(scale * (x-y)**2 for scale, x, y in zip(metric, u, v))

    def visit(vertices, depth):
        nonlocal nodes, near, tangent, deepest
        nodes += 1
        deepest = max(deepest, depth)
        if all(in_center(vertex) for vertex in vertices):
            near += 1
            return
        if tangent_covers(vertices):
            tangent += 1
            return
        if depth >= 55:
            raise ArithmeticError(f"Unverified simplex in {phase} at depth {depth}")
        i, j = max(pairs, key=lambda pair: squared_distance(vertices[pair[0]], vertices[pair[1]]))
        sums = [x+y for x, y in zip(vertices[i], vertices[j])]
        assert all(z % 2 == 0 for z in sums)
        mid = tuple(z//2 for z in sums)
        for k in (i, j):
            child = vertices.copy()
            child[k] = mid
            visit(child, depth+1)

    visit([tuple(DYADIC * (i == j) for j in range(dimension)) for i in range(dimension)], 0)
    assert nodes == 2*(near+tangent)-1
    return {"distinct_channel_rows": len(rows), "simplices_checked": nodes,
            "tangent_leaves": tangent, "central_leaves": near, "maximum_depth": deepest}

