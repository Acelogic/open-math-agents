"""Exact small-patch capacity obstruction on the ordinary strong square of C7."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import json

STABLE = [m for m in range(128) if not m & (((m << 1) | (m >> 6)) & 127)]
ALPHA = [max(s.bit_count() for s in STABLE if not s & ~m) for m in range(128)]
TRIPLES = [[i for i in range(7) if s >> i & 1] for s in STABLE if s.bit_count() == 3]


def canonical(p):
    return min(
        tuple(p[(shift + sign * i) % 7] for i in range(7))
        for shift in range(7)
        for sign in (-1, 1)
    )


def row_limit(k):
    return 2 * k + (k == 3)


def profiles(independence_limit):
    """Normalized row independence numbers compatible with every stable row triple."""
    return sorted(
        {
            canonical(p)
            for p in product(range(4), repeat=7)
            if all(
                sum(p[i] for i in triple) <= independence_limit for triple in TRIPLES
            )
        }
    )


def nonedges(points):
    return [
        sum(
            1 << j
            for j, (x, y) in enumerate(points)
            if (a - x) % 7 in (2, 3, 4, 5) or (b - y) % 7 in (2, 3, 4, 5)
        )
        for a, b in points
    ]


def independent(graph, mask, need):
    """Search for a clique of the requested size in the nonedge graph."""
    if not need:
        return True
    while mask.bit_count() >= need:
        b = mask & -mask
        mask -= b
        if independent(graph, mask & graph[b.bit_length() - 1], need - 1):
            return True
    return False


def contains_components(points, cycles, singles):
    """Find anticomplete straight C7 copies and pairwise anticomplete singletons."""
    pos = {p: i for i, p in enumerate(points)}
    graph = nonedges(points)
    all_words = (1 << len(points)) - 1
    lines = set()
    for a, b in ((1, 0), (0, 1), (1, 1), (1, -1)):
        for x, y in points:
            line = [((x + a * i) % 7, (y + b * i) % 7) for i in range(7)]
            if all(p in pos for p in line):
                lines.add(sum(1 << pos[p] for p in line))

    def choose(available, remaining):
        if not remaining:
            return independent(graph, available, singles)
        for line in lines:
            if line & ~available:
                continue
            allowed = available
            m = line
            while m:
                b = m & -m
                m -= b
                allowed &= graph[b.bit_length() - 1]
            if choose(allowed, remaining - 1):
                return True
        return False

    return choose(all_words, cycles)


def enumerate_order(all_profiles, independence_limit, order, control):
    candidates = [p for p in all_profiles if sum(map(row_limit, p)) >= order]
    retained = 0
    checked = 0
    examples = []
    for index, rows in enumerate(candidates):
        for columns in candidates[: index + 1]:
            row_loss = sum(map(row_limit, rows)) - order
            col_loss = sum(map(row_limit, columns)) - order

            def menu(profile, loss):
                return [
                    [
                        m
                        for m in range(128)
                        if ALPHA[m] == k and m.bit_count() >= row_limit(k) - loss
                    ]
                    for k in profile
                ]

            row_choices = menu(rows, row_loss)
            col_choices = menu(columns, col_loss)
            prefixes = [
                [{m & ((1 << t) - 1) for m in allowed} for allowed in col_choices]
                for t in range(8)
            ]

            def fill(t, words, col_masks, deficit):
                nonlocal checked, retained
                if t == 7:
                    if deficit:
                        return
                    checked += 1
                    points = [
                        (i, j)
                        for i, w in enumerate(words)
                        for j in range(7)
                        if w >> j & 1
                    ]
                    assert len(points) == order
                    if independent(
                        nonedges(points), (1 << order) - 1, independence_limit + 1
                    ):
                        return
                    retained += 1
                    assert control is not None and contains_components(points, *control)
                    if order in (14, 18, 28):
                        examples.append(words)
                    return
                for w in row_choices[t]:
                    loss = row_limit(rows[t]) - w.bit_count()
                    if loss > deficit:
                        continue
                    next_masks = [
                        m + (((w >> j) & 1) << t) for j, m in enumerate(col_masks)
                    ]
                    if all(
                        m in allowed for m, allowed in zip(next_masks, prefixes[t + 1])
                    ):
                        fill(t + 1, (*words, w), next_masks, deficit - loss)

            fill(0, (), [0] * 7, row_loss)
    return dict(
        profile_count=len(candidates),
        arrays_checked=checked,
        retained_arrays=retained,
        component_control=control,
        small_shape_representatives=examples,
    )


def main():
    seed = json.loads(
        (
            Path(__file__).resolve().parent.parent / "phase-patterns/seed367.json"
        ).read_text()
    )
    assert len(seed) == 367 and all(
        len(w) == 5 and all(0 <= x < 7 for x in w) for w in seed
    )
    assert all(
        any((a - b) % 7 in (2, 3, 4, 5) for a, b in zip(x, y))
        for i, x in enumerate(seed)
        for y in seed[i + 1 :]
    )
    c_lower = Fraction(13, 4)
    assert 367 > c_lower**5
    assert all(m.bit_count() <= row_limit(ALPHA[m]) for m in range(128))
    plans = {
        1: [(5, None)],
        2: [(9, None)],
        3: [(14, (1, 0))],
        4: [(18, (1, 1))],
        5: [(23, None)],
        6: [(27, (1, 3)), (28, (2, 0))],
    }
    target = Fraction(343, 31)
    cases = {}
    for independence_limit, trials in plans.items():
        candidates = profiles(independence_limit)
        maximum = max(sum(map(row_limit, p)) for p in candidates)
        cases[independence_limit] = {"row_ceiling": maximum}
        for order, control in trials:
            cases[independence_limit][str(order)] = enumerate_order(
                candidates, independence_limit, order, control
            )
            if control:
                lines, singletons = control
                assert Fraction(49, order) * (lines * c_lower + singletons) >= target
        small_order = trials[0][0] - 1
        assert Fraction(49 * independence_limit, small_order) >= target
        # A rejected threshold excludes every superset. Otherwise the ceiling
        # is covered by the exceptional orders enumerated above.
        if all(control is not None for _, control in trials):
            assert [u for u, _ in trials] == list(range(small_order + 1, maximum + 1))
    assert Fraction(49 * 7, 31) == target
    # cos(pi/7) is a root of 8x³-4x²-4x+1. The cubic is positive and
    # increasing from this rational point onward, excluding all larger roots.
    x = Fraction(83, 92)
    assert x > Fraction(1, 6) and 24 * x * x - 8 * x - 4 > 0
    assert 8 * x**3 - 4 * x * x - 4 * x + 1 > 0
    theta_upper = 7 * x / (1 + x)
    assert theta_upper == Fraction(83, 25) and theta_upper**2 < target
    print(
        json.dumps(
            dict(
                cases=cases,
                largest_patch=31,
                lower_bound=str(target),
                seed_capacity_lower=str(c_lower),
                theta_upper=str(theta_upper),
            ),
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
