"""Exact bounds for four codewords with prescribed seven-cycle edge histograms."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from math import exp, floor, lcm, prod
from pathlib import Path


GROUPS = {"weak": ((0, 2, 4, 6), (1,), (3,), (5,)),
          "strong": ((0,), (2,), (4,), (1, 3, 5), (6,))}
CHART = {"weak": ((0,), (1,), (0,), (2,), (0,), (3,), (0,)),
         "strong": ((0,), (2,), (1,), (2,), (0, 1), (2,), (3,))}
SCALE = 10**24


def ceildiv(a, b):
    return -(-a // b)


def small_log(n, d):
    """Enclose log(n/d) in integer units of 10^-24 for 1 <= n/d <= 2."""
    assert d <= n <= 2*d
    zb, za = n + d, n - d
    lo, hi = SCALE*za//zb, ceildiv(SCALE*za, zb)
    lo2, hi2 = lo*lo//SCALE, ceildiv(hi*hi, SCALE)
    low = high = 0
    for k in range(1, 52, 2):
        low += 2*lo//k
        high += ceildiv(2*hi, k)
        lo, hi = lo*lo2//SCALE, ceildiv(hi*hi2, SCALE)
    # The remaining atanh series, starting at power 53, costs less than one unit.
    assert 18*SCALE < 8*53*3**53
    return low, high + 1


LOG2 = small_log(2, 1)


@lru_cache(maxsize=32768)
def log_bounds(value):
    value = F(value)
    assert value > 0
    if value == 1:
        return F(0), F(0)
    if value < 1:
        lo, hi = log_bounds(1/value)
        return -hi, -lo
    n, d = value.as_integer_ratio()
    shift = n.bit_length()-d.bit_length()
    if n < d << shift:
        shift -= 1
    lo, hi = small_log(n, d << shift)
    return F(lo+shift*LOG2[0], SCALE), F(hi+shift*LOG2[1], SCALE)


def bracket(lo, hi, digits=6):
    """Integer comparisons certify both endpoints. A float only seeds the search."""
    unit = 10**digits
    a = floor(exp(float(lo))*unit)
    while log_bounds(F(a, unit))[1] >= lo:
        a -= 1
    b = a + 1
    while log_bounds(F(b, unit))[0] <= hi:
        b += 1
    assert log_bounds(F(a, unit))[1] < lo <= hi < log_bounds(F(b, unit))[0]
    return [f"{v//unit}.{v%unit:0{digits}d}" for v in (a, b)]


def entropy(table, side):
    return sum(p*log_bounds(1/p)[side] for p in table.values() if p)


def edges(x):
    return [tuple(sorted((x[j-1], x[j]))) for j in range(4)]


def orbit(x):
    return min(y[j:]+y[:j] for y in (x, x[::-1]) for j in range(4))


def phase_data(phase):
    groups, chart = GROUPS[phase], CHART[phase]
    fine = []
    for a in range(7):
        row = Counter()
        for v in (a, (a+1) % 7):
            for y in chart[v]:
                row[y] += F(1, 2*len(chart[v]))
        fine.append(row)
    mu = [sum(row[y] for row in fine)/7 for y in range(4)]
    pull = [[sum(row[y]/(7*len(chart[v])*mu[y]) for v in g for y in chart[v])
             for g in groups] for row in fine]
    assert all(sum(r) == 1 for r in pull)
    ordered = {(i,j):sum(r[i]*r[j] for r in pull)/7
               for i,j in product(range(len(groups)), repeat=2)}
    q = Counter()
    for (i,j), mass in ordered.items():
        if mass:
            q[tuple(sorted((i,j)))] += mass
    assert all(sum(ordered[i,j] for j in range(len(groups))) == F(len(g), 7)
               for i,g in enumerate(groups))
    xs = [x for x in product(range(len(groups)), repeat=4) if all(e in q for e in edges(x))]
    return groups, q, xs


def feasible_law(weights, q):
    """Repair a rational dihedrally invariant candidate to every exact edge marginal."""
    total = sum(weights.values())
    assert min(weights.values()) > 0 and all(weights[x] == weights[orbit(x)] for x in weights)
    p = {x:F(v, total) for x,v in weights.items()}
    edge = Counter()
    for x,v in p.items():
        edge[edges(x)[0]] += v
    retained = min(m/edge[e] for e,m in q.items())
    law = Counter({x:retained*v for x,v in p.items()})
    for (a,b),m in q.items():
        correction = (m-retained*edge[a,b])/2
        assert correction >= 0
        law[a,b,a,b] += correction
        law[b,a,b,a] += correction
    assert sum(law.values()) == 1 and min(law.values()) > 0
    for j in range(4):
        counts = Counter()
        for x,v in law.items():
            counts[x[j-1],x[j]] += v
        for (a,b),v in q.items():
            assert counts[a,b] == counts[b,a] == v/(1 if a == b else 2)
    return law


def events(x, order):
    prefix = ()
    for j in order:
        g = x[j]
        yield ("c", prefix), (0,0,0,1,2)[g]
        if g in (0,1):
            yield ("b", prefix), g
        prefix += (g,)


def optimal_loss(law, order, side):
    """Minimum expected log loss of the native conditional predictions for this order."""
    rows = defaultdict(Counter)
    for x,p in law.items():
        for key, symbol in events(x, order):
            rows[key][symbol] += p
    return sum(v*log_bounds(sum(row.values())/v)[side]
               for row in rows.values() for v in row.values())


def calibrated_law(xs, q, cert):
    den = cert["calibrated_denominator"]
    law = dict(zip(xs,(F(a,den) for a in cert["calibrated_strong_weights"]),strict=True))
    assert min(law.values()) > 0 and sum(law.values()) == 1
    prefixes = 0
    for j in range(4):
        margin = Counter()
        rows = defaultdict(Counter)
        for x,p in law.items():
            margin[x[j-1],x[j]] += p
            rows[x[:j]][x[j]] += p
        for (a,b),value in q.items():
            assert margin[a,b] == margin[b,a] == value/(1 if a == b else 2)
        for row in rows.values():
            assert 2*row[2] == row[0]+row[1]
            prefixes += 1
    # On groups the success factors relative to the empirical conditional law
    # are 3/2,3/2,3,1,1. The exact condition is checked at every reachable prefix.
    factors = (F(3,2), F(3,2), F(3), F(1), F(1))
    masses = defaultdict(Counter)
    for x,p in law.items():
        for k,s in events(x,range(4)):
            masses[k][s] += p
    probs = {k:{s:v/sum(row.values()) for s,v in row.items()} for k,row in masses.items()}
    for x,p in law.items():
        assert prod(probs[k][s] for k,s in events(x,range(4))) == p*prod(factors[g] for g in x)
    return law,prefixes


def anchor_palette_bound():
    """Certify the coverage density on every labeled cycle for one fixed adjacent word."""
    seed_path = Path(__file__).resolve().parents[1]/"phase-patterns"/"seed367.json"
    seed = [tuple(x) for x in json.loads(seed_path.read_text())]
    assert len(set(seed)) == len(seed) == 367
    assert all(len(x) == 5 and all(0 <= v < 7 for v in x) for x in seed)
    assert all(any((a-b)%7 not in (0,1,6) for a,b in zip(x,y)) for x,y in combinations(seed,2))
    profiles = Counter()
    for phase, times in (("weak",1), ("strong",15)):
        groups,q,_ = phase_data(phase)
        ids = {v:i for i,g in enumerate(groups) for v in g}
        for a in range(7):
            i = ids[a]
            row = []
            for b in range(7):
                j = ids[b]
                row.append(7*F(q[tuple(sorted((i,j)))])/
                           ((1+(i != j))*len(groups[i])*len(groups[j])))
            assert sum(row) == 1
            profiles[tuple(row)] += F(times,112)
    seed_log = log_bounds(367)[0]/5-log_bounds(7)[1]

    @lru_cache(maxsize=None)
    def coverage(row):
        den = lcm(*(v.denominator for v in row))
        counts = [int(v*den) for v in row]
        weights = [1]*7
        for _ in range(32):
            covers = [weights[i]+weights[i-2]+weights[i-4] for i in range(7)]
            weights = [max(1,sum(16384*weights[i]*counts[v]//(den*covers[v])
                                 for v in (i,(i+2)%7,(i+4)%7))) for i in range(7)]
        covers = [F(weights[i]+weights[i-2]+weights[i-4],sum(weights)) for i in range(7)]
        return max(seed_log,sum(v*log_bounds(b)[0] for v,b in zip(row,covers)))

    lower = []
    for tail in permutations(range(1,7)):
        if tail[0] > tail[-1]:
            continue
        order = (0,)+tail
        value = F(0)
        for p,weight in profiles.items():
            row = tuple(p[i] for i in order)
            canonical = min(row[i:]+row[:i] for i in range(7))
            value += weight*coverage(canonical)
        lower.append(value+log_bounds(7)[0])
    assert len(lower) == 360 and len(profiles) == 9
    assert min(lower) > log_bounds(F(3318,1000))[1]
    return bracket(min(lower),min(lower),6)


def uniform_upper(q, xs, cert):
    order = tuple(range(4))
    support = defaultdict(set)
    for x in xs:
        for k,s in events(x, order):
            support[k].add(s)
    probs = {k:{next(iter(ss)):F(1)} for k,ss in support.items() if len(ss) == 1}
    for kind, history, symbols, masses in cert["strong_prediction_rows"]:
        k = kind, tuple(history)
        assert k not in probs and symbols == sorted(support[k]) and len(symbols) > 1
        assert len(masses) == len(symbols) and all(type(m) is int and m > 0 for m in masses)
        probs[k] = {s:F(m,sum(masses)) for s,m in zip(symbols,masses,strict=True)}
    assert probs.keys() == support.keys() and all(sum(r.values()) == 1 for r in probs.values())
    cost = dict(zip(sorted(q), (F(v,10**9) for v in cert["strong_edge_cost_billionths"]), strict=True))
    orbit_size = Counter(map(orbit, xs))
    loss = Counter()
    for x in xs:
        score = prod(probs[k][s] for k,s in events(x, order))
        loss[orbit(x)] += log_bounds(1/score)[1]/orbit_size[orbit(x)]
    residual = max(v - sum(cost[e] for e in edges(x))/4 for x,v in loss.items())
    return sum(q[e]*cost[e] for e in q)+residual


def replay():
    cert = json.loads(Path(__file__).with_name("whole-word-rectangle-certificate.json").read_text())
    raw_lo, raw_hi = F(0), F(0)
    weak = {}
    phases = {}
    prefix_entropies = {k:[F(0),F(0)] for k in (2,3,4)}
    for phase, count in (("weak", 1), ("strong", 15)):
        groups, q, xs = phase_data(phase)
        pots = dict(zip(sorted(q), cert[phase+"_edge_potential"], strict=True))
        weights = {x:prod(pots[e] for e in edges(x)) for x in xs}
        law = feasible_law(weights, q)
        upper = log_bounds(sum(weights.values()))[1] - 4*sum(
            v*log_bounds(pots[e])[0] for e,v in q.items())
        # Uniformly and independently expand each grouped letter to a raw letter.
        multiplicity = [sum(F(4*len(g),7)*log_bounds(len(g))[j] for g in groups) for j in (0,1)]
        raw_lo += F(count,16)*(entropy(law,0)+multiplicity[0])
        raw_hi += F(count,16)*(entropy(law,1)+multiplicity[1])
        cycle = {tuple(sorted((i,(i+1)%7))) for i in range(7)}
        for i,j in combinations(range(4),2):
            reachable = {tuple(sorted((a,b))) for x in law for a in groups[x[i]] for b in groups[x[j]]}
            assert cycle <= reachable
            if phase == "weak":
                assert set(combinations((0,2,4,6),2)) <= reachable
        phases[phase] = {"configurations": len(xs), "edge_types": len(q),
                         "dihedral_orbits": len(set(map(orbit,xs)))}
        if phase == "weak":
            weak = {"lower": entropy(law,0), "type_upper":entropy(law,1), "upper":upper}
            matched = law
        else:
            strong_upper = uniform_upper(q, xs, cert)
            orbits = sorted(set(map(orbit,xs)))
            size = Counter(map(orbit,xs))
            masses = dict(zip(orbits,cert["strong_orbit_masses"],strict=True))
            hard = feasible_law({x:F(masses[orbit(x)],size[orbit(x)]) for x in xs}, q)
            orders = list(permutations(range(4)))
            hard_lower = min(optimal_loss(hard,o,0) for o in orders)
            type_upper = optimal_loss(law,(0,1,2,3),1)
            matched,prefixes = calibrated_law(xs,q,cert)
            matched_score = [optimal_loss(matched,(0,1,2,3),j) for j in (0,1)]
            matched_raw = [entropy(matched,j)+multiplicity[j] for j in (0,1)]
        for k, bounds in prefix_entropies.items():
            projection = Counter()
            for x,v in matched.items():
                projection[x[:k]] += v
            for j in (0,1):
                bounds[j] += F(count,16)*(entropy(projection,j)+F(k,4)*multiplicity[j])
    chart = [(22*log_bounds(2)[j]-90*log_bounds(3)[1-j])/28 for j in (0,1)]
    assert log_bounds(7)[1]+chart[1]/4 < log_bounds(F(3318,1000))[0]
    # cos(pi/7) is the root of this cubic above sqrt(3)/2. The cubic is
    # increasing on [6/7,1], which contains the root and the lower endpoint.
    cosine_lower = F(9009688,10**7)
    assert F(6,7) < cosine_lower < 1 and 8*cosine_lower**3-4*cosine_lower**2-4*cosine_lower+1 < 0
    assert (cosine_lower/(1+cosine_lower))**112 > F(2**22,3**90)
    uniform = (weak["upper"]+15*strong_upper)/16
    method_floor = (weak["lower"]+15*hard_lower)/16
    fixed = (weak["type_upper"]+15*type_upper)/16
    target = [raw_lo+chart[0], raw_hi+chart[1]]
    work_cut = [raw_lo-F(132,86)*log_bounds(7)[1], raw_hi-F(132,86)*log_bounds(7)[0]]
    matched_log = [(weak[k]+15*matched_score[j])/16 for j,k in enumerate(("lower","type_upper"))]
    weak_hidden = [F(16,7)*log_bounds(4)[j] for j in (0,1)]
    matched_from_raw = [(weak[k]+weak_hidden[j]+15*matched_raw[j])/16+chart[j]
                        for j,k in enumerate(("lower","type_upper"))]
    assert max(matched_log[0],matched_from_raw[0]) <= min(matched_log[1],matched_from_raw[1])
    working_saving = [F(132,86)*log_bounds(7)[j]+chart[j] for j in (0,1)]
    assert F(1076670,10**10) < working_saving[0] <= working_saving[1] < F(1076671,10**10) < F(1,9000)
    specified = F(15,16)*F(2,7)
    assert working_saving[1] < 2*specified*F(1,70)**2
    prefixes_log = {k:[h[j]+F(k,4)*chart[j] for j in (0,1)] for k,h in prefix_entropies.items()}
    rates = {str(k):bracket(matched_log[0]-h[1],matched_log[1]-h[0],7)
             for k,h in prefixes_log.items() if k < 4}
    assert method_floor <= uniform and target[1] < fixed < uniform
    return {"phases":phases, "strong_nondeterministic_predictor_rows":len(cert["strong_prediction_rows"]),
            "all_rectangles_ceiling":bracket(uniform,uniform,7),
            "native_whole_role_type_only_minimax":bracket(method_floor,uniform,6),
            "fixed_raw_histogram_ceiling":bracket(fixed,fixed,7),
            "forced_at_B_for_fixed_histogram":bracket(*target, digits=7),
            "forced_at_working_cut_for_fixed_histogram":bracket(*work_cut, digits=7),
            "calibrated_rectangle_exact_threshold":bracket(*matched_log,digits=8),
            "calibrated_reachable_strong_prefixes":prefixes,
            "specified_last_bit_frequency":str(specified),
            "fixed_prefix_attainable_extension_rates":rates,
            "calibrated_three_word_prefix_ceiling":bracket(*prefixes_log[3],digits=7),
            "certified_one_anchor_coverage_times_seven_lower_bound":anchor_palette_bound(),
            "sufficient_rms_change_in_last_bit_probability":"1/70",
            "sufficient_uniform_log_score_gain_for_working_cut":"1/9000 nat per physical site"}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2, sort_keys=True))
