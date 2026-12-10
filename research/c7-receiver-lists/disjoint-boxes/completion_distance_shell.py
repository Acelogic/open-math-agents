"""Exact comparisons for weighted close pairs and a star inside a completion library."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import completion_library_menus as menus

s = menus.s
LO, HI = F("3.31766"), F("3.31767")
ADJ_LIMIT = F("1.0397184")
PARTITION_TARGET = F("1.03955")
DEGREE = F("1.0195")
CUTOFF = F("3.317")
FAR = F(9, 4000)


def log_product(*terms):
    return s.shared.linear(*[(power, s.rect.log_bounds(value)) for power, value in terms])


def intervals(rates):
    return {name: s.rect.bracket(*bounds, digits=8) for name, bounds in rates.items()}


def shell():
    def polynomial(t):
        x = t/(7-t)
        return 8*x**3 - 4*x**2 - 4*x + 1
    assert polynomial(LO) < 0 < polynomial(HI) and LO/(7-LO) > F(4, 5)
    beta_lo = (7-HI)/(2*HI)
    beta_hi = (7-LO)/(2*LO)
    lam, p = F(1, 585), F(3, 2000)
    g0 = 1+(HI-1)*lam**2
    u = (2*lam+(HI-2)*lam**2)/(1+(LO-1)*lam**2)
    u_lower = (2*lam+(LO-2)*lam**2)/g0
    assert p < u_lower <= u < 1
    ratio = (beta_lo+(1-beta_lo)*u)/(beta_lo+(1-beta_lo)*p)
    energy = log_product((-F(1, 200),lam),(1,g0),(FAR,u/p),(1,ratio),(1,1+(HI-1)*p))
    assert energy[1] < s.rect.log_bounds(F("1.039491"))[0]
    block = log_product((1,CUTOFF/HI),(F(1, 20000),comb(40000,100)),(F(1,200),LO-1))
    assert block[0] > s.rect.log_bounds(PARTITION_TARGET)[1]

    # Constants in the hereditary count, including the older small-adjacency and sign bounds.
    mode = log_product((1,400),(-F(399,400),399),(F(1,400),LO-1))
    small_far = s.shared.linear((1,s.rect.log_bounds(HI)),(1,energy),(-2,mode))
    small_adj = s.shared.linear((1,s.rect.log_bounds(HI*ADJ_LIMIT)),(-2,mode))
    few_neighbors = s.shared.linear((1,s.rect.log_bounds(HI*DEGREE)),(-1,mode))
    assert small_far[1] < s.rect.log_bounds(F("3.316265"))[0]
    assert small_adj[1] < s.rect.log_bounds(F("3.316994"))[0]
    assert few_neighbors[1] < s.rect.log_bounds(F("3.3168"))[0]
    t = F(1,800)
    z0 = 1+(HI-1)*t**2
    zf = 2*t+(HI-2)*t**2
    za = beta_hi*(1-t)**2+zf
    assert 2*za > z0 and (z0+2*zf)**200 * 2*za < ADJ_LIMIT**200*z0*t
    sign_weight = F("0.5561")
    assert F(8,11)**8 * F(3,11)**3 > sign_weight**11
    assert za/z0 < sign_weight and (F("1.0004")*(z0+2*zf))**200 < ADJ_LIMIT**200*t

    q, m = 560000, 45
    assert 7*factorial(10)//q == m and F("3.316994")/CUTOFF < F(q-1,q)
    assert sum(F(comb(q,j),(q-1)**j) for j in range(5)) > F(8,3)
    assert F(3,8)*F(m+2,m+1)**2 < 1
    old_fraction = 4*(q*(m+1))**2*F(3,8)**m
    assert old_fraction < F("0.000181")
    assert F("3.316265")/CUTOFF < F(4999,5000)
    floor = 25_000_000
    assert 7*factorial(10) >= floor and F(floor+2,floor+1)**2*F(4999,5000) < 1
    assert (floor+1)**2 * 10**6 < 2**(floor//5000)
    assert old_fraction+F(1,10**6) < F(1,5000)
    return intervals({"mean_energy_for_small_far_count":energy,
                      "partition_mean_at_rate_3_317_lower":block,
                      "small_far_exceptional_base":small_far,
                      "small_adjacent_exceptional_base":small_adj,
                      "low_degree_exceptional_base":few_neighbors,
                      "neighbors_in_one_menu_lower":log_product((1,DEGREE/F("1.01434653")))})


def star():
    freq = F(19,20)
    distant = F(3,1250)
    cells, _ = menus.halves.phase_tables("strong")
    raw0 = [sum(raw[i]*(1-menus.SIGNAL.get(tuple(sorted(j)),0))
                for j,(_,_,_,raw,_) in cells.items()) for i in range(7)]
    available = 7*min(raw0)
    assert available == F(99223,104000) > freq+distant
    assert FAR < distant < F(1,400)
    rows = [[F(1,2) if i == x else F(1,4) if (i-x)%7 in (1,6) else F(0)
             for i in range(7)] for x in range(7)]
    assert all(sum(row) == 1 for row in rows)
    assert all(sum(row[i] for row in rows) == 1 for i in range(7))
    alph = set(range(7))
    weak = [(g,) for g in combinations(range(7),4)]
    strong = [(*sorted(set(marked)-{w}),w,tuple(sorted(alph-set(marked)-{u})),u)
              for marked in combinations(range(7),3) for w in marked for u in sorted(alph-set(marked))]
    def score(chart):
        return s.shared.linear(*[(F(1,7),s.roots.chart_value(row,chart)) for row in rows])
    weak_min = s.roots.minimum([score(chart) for chart in weak])
    strong_min = s.roots.minimum([score(chart) for chart in strong])
    assert len(weak) == 35 and len(strong) == 420
    assert min(weak_min[0],strong_min[0]) > s.times(F(1,2),s.LOG2)[1]
    beta_lower = (7-HI)/(2*HI)
    weight = log_product((freq/2,2*beta_lower))
    assert weight[0] > s.rect.log_bounds(F("1.05078"))[1]
    sign_fraction = log_product((1,F("1.0004")),(-freq/2,2*F("0.5561")))
    assert sign_fraction[1] < 0
    return {"uniform_fraction_available_in_strong_zero_cells":str(available),
            "far_fraction":str(distant),"adjacent_fraction":str(freq/2),
            "chart_counts":[len(weak),len(strong)],
            "growth_bases":intervals({"weak_star_chart_minimum":weak_min,
                                      "strong_star_chart_minimum":strong_min,
                                      "satellites":s.times(freq/2,s.LOG2),
                                      "center_predicted_fraction_upper":sign_fraction,
                                      "center_weight_lower":weight})}


if __name__ == "__main__":
    print(json.dumps({"far_fraction_strictly_above":str(FAR),"far_fraction_at_most":"1/200",
                      "mask_tilt":"1/585","comparison_parameter":"3/2000",
                      "shell_growth_bases":shell(),"star":star()},indent=2))
