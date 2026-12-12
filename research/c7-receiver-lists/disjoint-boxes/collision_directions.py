"""Exact replay for the C7 direction count. Run python3 -I collision_directions.py.

Failure modes to exclude include a wrong Lovasz root, a reversed rate
inequality, rounding away a partial group, counting only fixed linear
measurements, and treating a singular list or a zero subsum as a basis.
The finite example compares all 2 by 2 matrices with direct transmission
and with disjoint binary translates, including differences at wraparound.
For additive changes the failure modes include losing cross pairs when two
halves are merged and replacing a nonlinear offset by its affine part.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json

if not __debug__:
    raise SystemExit("Keep assertions enabled")


def constants():
    # t = 7 cos(pi/7)/(1+cos(pi/7)) is the unique root above 3.
    def cubic(t):
        return t**3 + 7*t*t - 49*t + 49
    lo, hi = Q(3317667, 10**6), Q(33176673, 10**7)
    assert cubic(3) < 0 and 3 < lo < hi and cubic(lo) < 0 < cubic(hi)
    assert 7**53 < lo**86
    loss = Q(10028, 10000)
    assert 2 < loss**256
    # Raise (7/t) (t/B)^1000 loss < 11/5 to the 86th.
    assert (7*loss)**86 * hi**(999*86) < 7**53000 * Q(11,5)**86

    assert Q(25,64) / (Q(2,5) - Q(3,8))**2 == 625
    assert Q(11,5)**24 < 2 * Q(5,2)**20
    assert 2**5 < Q(20,11)**6
    assert Q(5,6) + Q(1,10) == Q(14,15)
    assert Q(14,15) + Q(1,240) + Q(1,16) == 1
    assert Q(1,24) - Q(16,512) == Q(1,96)
    assert 1024 >= 10*96 and 2**10 > 625
    assert Q(1,512) - Q(1,1024) == Q(1,1024)
    assert Q(6,5) * 10**308 < 2**1024
    # r*d <= b^2/4096 with d >= b >= 1024. Bound 7 by 2^3.
    # Rounding the group size costs a factor of at most 2.
    assert Q(1,1024) + Q(3,4096) + Q(1,512) < Q(1,256)
    # All possible transcripts lie in a list of 7^(r*(d+1)) cells.
    cost = Q(3,4096)*(1 + Q(1,1024)) + Q(1,512*1024) + Q(1,1024**2)
    assert Q(1,1024) - cost > Q(1,8192)
    assert Q(51,20)**33 < Q(11,5)**40
    assert 40*26 >= 1024 and 14 < 2**4
    assert 4*53*2048 <= 40**2*272
    return dict(theta_interval=[str(lo), str(hi)], exponent="53/86",
                group_size_loss_bound=str(loss), near_threshold="11/5",
                block_min=1024, block_fraction_min="1/1000",
                single_exponent="1/1024", robust_exponent="1/8192",
                transcript_cost_per_b_squared_at_most=str(cost))


points = list(product(range(7), repeat=2))
zero = (0,0)


def shift(x, a, k):
    return tuple((u+k*v) % 7 for u,v in zip(x, a, strict=True))


def difference(x, y):
    return shift(x, y, -1)


def joint_output(x, y):
    return all({u, (u+1) % 7} & {v, (v+1) % 7} for u,v in zip(x, y, strict=True))


def exhaustive(code):
    # Count the terms of g ignoring their strictly positive magnitudes.
    # Zero versus positive is preserved throughout the averaging recursion.
    g = Counter(difference(x[:2], y[:2]) for x,y in product(code, repeat=2)
                if joint_output(x[2:], y[2:]))
    assert g[zero] == len(code)
    assert all(g[x] == g[difference(zero, x)] for x in points)
    counts = Counter()
    for a,b in product(points, repeat=2):
        counts["matrices"] += 1
        succeeds = g[a] == 0 and 2*g[b] + g[shift(b,a,1)] + g[shift(b,a,-1)] == 0
        signed = [shift(shift(zero,a,i),b,j) for i,j in product((-1,0,1), repeat=2)
                  if (i,j) != zero]
        assert succeeds == all(g[z] == 0 for z in signed)
        corners = [zero, a, b, shift(a,b,1)]
        assert succeeds == all(g[difference(x,y)] == 0
                               for i,x in enumerate(corners) for y in corners[:i])
        det = (a[0]*b[1] - a[1]*b[0]) % 7
        if not det:
            counts["singular_passes"] += int(succeeds)
            continue
        counts["invertible"] += 1
        inv = pow(det, -1, 7)
        moved = [((b[1]*x-b[0]*y)*inv % 7, (a[0]*y-a[1]*x)*inv % 7, *rest)
                 for x,y,*rest in code]
        assert len(set(moved)) == len(code)
        assert succeeds == all(not joint_output(x,y) for i,x in enumerate(moved)
                               for y in moved[:i])
        counts["invertible_passes"] += int(succeeds)
    assert counts["matrices"] == 2401 and counts["invertible"] == 48*42
    assert 0 < counts["invertible_passes"] < counts["invertible"]
    return dict(size=len(code), support=len(g), **counts)


def offsets(delta):
    # F(i,j) = delta*i*j on a binary square. Add arbitrary columns a,b.
    # Independent verification uses disjoint sets of possible received words.
    counts = Counter()
    corners = list(product((0,1), repeat=2))
    for a,b in product(points, repeat=2):
        words = [zero, a, b, shift(shift(a,b,1),delta,1)]
        outputs = {shift(x,e,1) for x in words for e in corners}
        succeeds = len(outputs) == 16
        cross = [sum(joint_output(words[i], words[j]) for i,j in pairs)
                 for pairs in [[(0,1),(2,3)], list(product((0,1),(2,3)))]]
        assert succeeds == (cross == [0,0])
        ternary = (a,b,shift(a,b,1),difference(a,b))
        linear_success = all(not joint_output(x,zero) for x in ternary)
        counts["changes"] += 1
        counts["first_merge_passes"] += int(cross[0] == 0)
        counts["both_merges_pass"] += int(succeeds)
        counts["disagree_with_linear"] += int(succeeds != linear_success)
    assert (counts["disagree_with_linear"] == 0) == (delta == zero)
    assert 0 < counts["both_merges_pass"] < counts["first_merge_passes"] < 2401
    return dict(offset_11=delta, **counts)


def replay():
    c = [tuple(map(int,w)) for w in "00 12 24 26 32 44 46 51 63 65".split()]
    return dict(constants=constants(), two_letters=exhaustive(c),
                linear_square=offsets(zero), nonlinear_square=offsets((1,2)),
                fixed_check=exhaustive([(x,y,(2*x+y*y)%7) for x,y in c]))


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2, sort_keys=True))
