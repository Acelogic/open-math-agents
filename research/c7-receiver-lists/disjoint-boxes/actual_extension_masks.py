"""Exact mask-channel and entropy rates for true extensions of shared words."""

from fractions import Fraction as F
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import schedule_list_packing as packing

s = packing.schedules


def replay():
    y_entropy, bit_entropy, given_y, z_entropy, native = [], [], [], [], []
    probabilities = {}
    for phase, fraction in (("weak", s.W), ("strong", s.S)):
        marked = (0, 2, 4, 6) if phase == "weak" else (0, 2, 4)
        chart = ((0, 2, 4, 6),) if phase == "weak" else (0, 2, 4, (1, 3, 5), 6)
        raw = s.pair_channel(phase)
        posterior, _, coarse = s.roots.overlap.channels(phase)
        rate = tuple(sum(row[i] for i in marked) for row in raw)
        assert rate == tuple(sum(p*c[0] for p,c in zip(row, coarse)) for row in posterior)
        even = F(5,8) if phase == "weak" else F(1,2)
        odd = F(1,2) if phase == "weak" else F(5,12)
        assert rate == (even, odd, even, odd, even, odd,
                        even if phase == "weak" else F(1,4))
        probabilities[phase] = [str(t) for t in rate]
        for x in rate:
            given_y.append((fraction/7, s.binary(x)))
        for mass, y in packing.posterior_cells(phase, 2):
            z = tuple(sum(y[i]*raw[i][j] for i in range(7)) for j in range(7))
            bz = sum(z[j] for j in marked)
            assert bz == sum(x*t for x,t in zip(y,rate))
            y_entropy.append((fraction*mass, s.roots.entropy(y)))
            z_entropy.append((fraction*mass, s.roots.entropy(z)))
            bit_entropy.append((fraction*mass, s.binary(bz)))
            native.append((fraction*mass, s.roots.chart_value(y, chart)))

    # Curvature inequalities at every interpolated binary-input parameter.
    # Completing the square leaves the same strictly positive remainder.
    assert 201*933-433**2 == 44 and 16*59-30**2 == 44
    contraction = F(67,1000)
    assert F(1,60) < contraction
    h = s.shared.linear(*bit_entropy)
    hc = s.shared.linear(*given_y)
    required = s.plus(s.B_OVER_7, s.shared.linear(*y_entropy))
    discrepancy = s.shared.linear((1,s.shared.linear(*native)),(-1,required))
    assert 0 < discrepancy[0]
    prediction = s.times(contraction, discrepancy)
    assert prediction[1] < F(933,10**8)
    many_masks = s.shared.linear((1,h),(-1,prediction))
    many_roots = s.shared.linear((1,required),(1,hc),(-1,h))
    seed_class = s.plus(s.roots.SEED_LOG, s.shared.linear(*z_entropy))
    assert seed_class[0] > h[1] and many_masks[0] > hc[1] and many_roots[0] > 0
    bracket=lambda value:s.rect.bracket(*value,digits=7)
    return {"binary_channel_in_raw_letter_order":probabilities,
            "strong_contraction_upper":"67/1000","weak_contraction_upper":"1/60",
            "actual_bit_prediction_nats_upper":"0.00000933",
            "masks_for_each_full_root":bracket(hc),
            "different_heavily_used_actual_masks":bracket(many_masks),
            "shared_full_roots_using_each_popular_mask":bracket(many_roots),
            "geometric_mask_capacity_at_this_type":bracket(h),
            "unconditional_ordinary_extension_type_lower":bracket(seed_class),
            "shared_word_rate":bracket(required),"native_rate":bracket(s.shared.linear(*native))}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2, sort_keys=True))
