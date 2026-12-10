"""Replay the universal completion-library construction and its moment lower bound."""
from collections import defaultdict
from fractions import Fraction as F
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import complementary_pattern_halves as halves
import fine_channel_moments as moments

s = halves.s
SIGNAL = {(0, 2): F(13, 80), (1, 2): F(1, 500), (2, 2): F(1, 52)}
DELTA = F(1, 50_000_000)


def conditional_entropy(joint):
    return s.shared.linear(*[(sum(row), s.roots.entropy([x/sum(row) for x in row]))
                             for row in joint.values() if sum(row)])


def site_rates(phase):
    cells, _ = halves.phase_tables(phase)
    by_signal = defaultdict(lambda: [F(0)]*7)
    by_pattern = {}
    signal_entropy_given_pattern = []
    rho = tuple(sum(row[4][i] for row in cells.values()) for i in range(4))
    chart = s.rect.CHART[phase]
    for pair, (mass, _, _, raw, fine) in cells.items():
        # The raw completion is a fixed randomization of its fine output.
        for x, box in enumerate(chart):
            assert raw[x] == sum(fine[i]/(7*len(box)*rho[i]) for i in box)
        by_pattern[pair] = raw
        mark = SIGNAL.get(tuple(sorted(pair)), F(0)) if phase == "strong" else F(0)
        signal_entropy_given_pattern.append((mass, s.binary(mark)))
        for u, probability in enumerate((1-mark, mark)):
            for i, x in enumerate(raw):
                by_signal[u][i] += x * probability
    hu = s.roots.entropy([sum(row) for row in by_signal.values()])
    cost = s.shared.linear((1, hu), (-1, s.shared.linear(*signal_entropy_given_pattern)))
    hx_u = conditional_entropy(by_signal)
    raw_info = s.shared.linear((1, s.LOG7), (-1, hx_u))
    hj = s.roots.entropy([r[0] for r in cells.values()])
    hx_j = conditional_entropy(by_pattern)
    # Direct evaluation of both single-word native chart caps, before using calibration.
    constant_chart = halves.pairs.conditional_chart(phase, {0: s.UNIFORM})
    signal_chart = halves.pairs.conditional_chart(phase, by_signal)
    pattern_chart = halves.pairs.conditional_chart(phase, by_pattern)
    s.close(signal_chart, s.shared.linear((1, constant_chart), (-1, raw_info)))
    s.close(pattern_chart, s.shared.linear((1, constant_chart), (1, hx_j), (-1, s.LOG7)))
    return cost, raw_info, hj, constant_chart, signal_chart, pattern_chart


def divergence(p, reference):
    return s.shared.linear(*[(x, s.rect.log_bounds(x/y)) for x, y in zip(p, reference) if x])


def check_signal_barrier():
    tighter = F(1, 128)
    weak = moments.verify_phase("weak", order=200, radius=tighter)
    merged = moments.verify_phase("strong", order=240, radius=tighter,
                                  variance=F(3, 10), merge_marked=True)
    strong_raw = F(2, 3)/moments.RATIO + F(1, 3)*F(1, 3)
    assert strong_raw == F(169, 441) < F(2, 5)
    rows, prior, rho = moments.exact_channel("strong")
    fourth = F(1, 4)
    half = F(1, 2)
    tilted = {(half, 0, 0, half): F(85, 100), (0, 0, half, half): F(2, 100),
              (fourth, 0, fourth, half): F(13, 100)}
    nu = [tilted.get(row, 0) for row in rows]
    assert sum(nu) == 1
    image = [sum(x*row[i] for x, row in zip(nu, rows)) for i in range(4)]
    input_kl = divergence(nu, prior)
    output_kl = divergence(image, rho)
    assert input_kl[0] > 0 and output_kl[0] > F(15, 37)*input_kl[1]
    return {"weak_raw_L80_to_L200": weak, "strong_merged_L80_to_L240": merged,
            "auxiliary_center_radius": str(tighter), "merged_centered_variance_bound": "3/10",
            "strong_raw_KL_coefficient_upper": str(strong_raw), "all_raw_KL_upper": "2/5",
            "fine_KL_witness_strictly_above": "15/37"}


def replay():
    checks = {phase: moments.verify_phase(phase) for phase in ("weak", "strong")}
    by_phase = [(s.W, site_rates("weak")), (s.S, site_rates("strong"))]
    cost, gain, h_pattern, stationary, chart_u, chart_j = [
        s.shared.linear(*[(w, values[i]) for w, values in by_phase]) for i in range(6)]
    s.close(stationary, s.B)
    menu = s.times(F(1, 2), cost)
    library = s.shared.linear((1, s.B), (-F(1, 2), gain))
    s.close(library, s.times(F(1, 2), s.plus(stationary, chart_u)))
    single_pattern = s.times(F(1, 2), s.plus(stationary, chart_j))
    bridges = s.times(F(1, 2), h_pattern)
    threshold = s.times(F(1, 5), s.rect.log_bounds(392))
    exponent = moments.RATIO
    required = s.shared.linear((exponent, s.B), (-exponent, threshold))
    finite_penalty = moments.Q * DELTA
    rich = s.shared.linear((1, bridges), (-1, required))
    finite = s.plus(rich, (finite_penalty, finite_penalty))
    assert single_pattern[1] < library[0] and library[1] < threshold[0] < s.B[0]
    assert required[1] < menu[0] and finite[1] < bridges[0]
    rates = {
        "capacity_cutoff": s.B, "pattern_count": bridges,
        "collection_size_for_one_fixed_pattern": single_pattern,
        "collection_size_for_the_binary_signal": library,
        "five_coordinate_library_size": threshold,
        "maximum_menu_needed_in_any_code": menu,
        "minimum_menu_required_at_the_cutoff": required,
        "maximum_rich_patterns_per_library": rich,
        "finite_rich_patterns_per_library": finite,
        "finite_minimum_menu_at_the_cutoff": s.plus(required, (-finite_penalty, -finite_penalty)),
        "bound_on_any_fine_moment_lower_base": s.times(F(37, 15), s.shared.linear((1, s.B), (-1, threshold))),
        "lower_limit_of_raw_type_menu_formula": s.times(F(5, 2), s.shared.linear((1, s.B), (-1, threshold))),
    }
    return {"moment": {"input_Lp": moments.P, "output_Lq": moments.Q, "q_over_p": str(exponent),
                       "center_radius": str(moments.RADIUS),
                       "centered_variance_bound": str(moments.VARIANCE), "phases": checks},
            "method_limits": check_signal_barrier(),
            "signal_one_given_strong_unordered_pair": {str(k): str(v) for k,v in SIGNAL.items()},
            "right_fraction_each_phase": "1/2", "finite_degree_deficit_nats_per_site": str(DELTA),
            "growth_bases": {name: s.rect.bracket(*value, digits=8) for name, value in rates.items()}}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
