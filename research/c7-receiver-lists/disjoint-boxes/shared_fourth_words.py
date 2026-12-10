"""Replay bounds for two calibrated seven-cycle rectangles sharing their fourth word."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import whole_word_rectangles as rect


ZERO = (F(0), F(0))


def linear(*terms):
    """Enclose a signed linear combination of outward-rounded intervals."""
    lo, hi = ZERO
    for a, (left, right) in terms:
        lo += a*(left if a >= 0 else right)
        hi += a*(right if a >= 0 else left)
    return lo, hi


def ent(masses):
    return tuple(sum(p*rect.log_bounds(1/p)[j] for p in masses.values() if p) for j in (0,1))


def bit_mass(a,b):
    if not a or not b:
        return ZERO
    return linear((a,rect.log_bounds((a+b)/a)),(b,rect.log_bounds((a+b)/b)))


def phase_law(phase, cert):
    groups,edges,columns = rect.phase_data(phase)
    if phase == "strong":
        law,_ = rect.calibrated_law(columns,edges,cert)
    else:
        prices = dict(zip(sorted(edges),cert["weak_edge_potential"],strict=True))
        weights = {x:prod(prices[e] for e in rect.edges(x)) for x in columns}
        law = rect.feasible_law(weights,edges)
    return groups,law


def shared_pair_statistics(phase,groups,law):
    # Six role pairs in either four-word branch have the support needed by
    # a header. For the nine cross-branch pairs, positivity of every q(h,k)
    # below gives all 49 raw pairs by independent uniform expansion.
    cycle = {(a,(a+1)%7) for a in range(7)}
    even_clique = set(combinations((0,2,4,6),2))
    for i,j in combinations(range(4),2):
        projected = {(a,b) for column,mass in law.items() if mass
                     for a in groups[column[i]] for b in groups[column[j]]}
        assert cycle <= projected
        if phase == "weak":
            assert even_clique <= projected
    prefix = Counter()
    joint = defaultdict(Counter)
    coarse = (0,0,0,1,2) if phase == "strong" else (0,1,2,3)
    for x,mass in law.items():
        prefix[x[:3]] += mass
        joint[x[:3]][x[3]] += mass
    marginal = [F(len(g),7) for g in groups]
    assert all(sum(row[g] for row in joint.values()) == v for g,v in enumerate(marginal))
    signatures = {}
    signature_mass = Counter()
    for h,v in prefix.items():
        sig = tuple(sum(joint[h][g] for g,d in enumerate(coarse) if d == c)/v
                    for c in sorted(set(coarse)))
        signatures[h] = sig
        signature_mass[sig] += v
    min_distance = min(sum((a-b)**2 for a,b in zip(s,t)) for s,t in combinations(signature_mass,2))
    assert min_distance > F(1,10**22)
    hidden = linear((1,ent(prefix)),(-1,ent(signature_mass)))

    masks = []
    for symbol in ((1,2,3) if phase == "weak" else (4,)):
        selected = {h for h,row in joint.items() if row[symbol] and symbol in (h[0],h[2])}
        s = sum(prefix[h] for h in selected)
        b = sum(joint[h][symbol] for h in selected)
        overlap = 2*b-marginal[symbol]
        advantage = overlap-s*s
        assert advantage > (F(16886,10**6) if phase == "weak" else F(10856,10**6))
        masks.append({"group":symbol,"prefix_contexts":len(selected),
                      "mask_fraction":rect_interval(s,7),
                      "necessary_intersection_fraction":rect_interval(overlap,7),
                      "excess_above_independent_fraction":rect_interval(advantage,7)})

    # The two triples are independent given the last raw letter. Equal groups
    # have uniform raw expansions, so the information can be computed on groups.
    mutual = ZERO
    marked_entropy = ZERO
    shared_loss = ZERO
    q_total = F(0)
    q_rows = Counter()
    for i,(h,ph) in enumerate(prefix.items()):
        for j,(k,pk) in enumerate(prefix.items()):
            if j < i:
                continue
            copies = 1 if i == j else 2
            cell = [F(joint[h][g])*joint[k][g]/mu for g,mu in enumerate(marginal)]
            q = sum(cell)
            assert q > 0
            q_rows[h] += q
            if h != k:
                q_rows[k] += q
            q_total += copies*q
            mutual = linear((1,mutual),(copies*q,rect.log_bounds(q/(ph*pk))))
            coarse_masses = Counter()
            for g,mass in enumerate(cell):
                coarse_masses[coarse[g]] += mass
            row_loss = linear(*[(mass,rect.log_bounds(q/mass))
                                for mass in coarse_masses.values() if mass])
            if phase == "strong":
                marked_entropy = linear((1,marked_entropy),(copies,bit_mass(cell[0]+cell[1],cell[2])))
                row_loss = linear((1,row_loss),(1,bit_mass(cell[0],cell[1])))
            shared_loss = linear((1,shared_loss),(copies,row_loss))
    assert q_total == 1 and q_rows == prefix
    slack = (linear((1,bit_mass(F(2,7),F(1,7))),(-1,marked_entropy))
             if phase == "strong" else ZERO)
    multiplicity = linear(*[(p,rect.log_bounds(len(g))) for g,p in zip(groups,marginal)])
    raw_h3 = linear((1,ent(prefix)),(3,multiplicity))
    raw_h4 = linear((1,ent(law)),(4,multiplicity))
    reverse = ((rect.optimal_loss(law,(3,0,2,1),0),rect.optimal_loss(law,(3,0,2,1),1))
               if phase == "strong" else ent(law))
    stats = {"prefix_contexts":len(prefix),"distinct_coarse_predictions":len(signature_mass),
             "necessary_masks":masks}
    return {"h3":raw_h3,"h4":raw_h4,"mutual":mutual,"slack":slack,"hidden":hidden,
            "reverse":reverse,"shared_loss":shared_loss},stats


def rect_interval(x,digits):
    unit = 10**digits
    t = x*unit
    lo = t.numerator//t.denominator
    hi = -(-t.numerator//t.denominator)
    return [f"{n//unit}.{n%unit:0{digits}d}" for n in (lo,hi)]


def pair_block_bound(phase,law):
    # The choice for the strong wildcard is fine bit zero in all four roles.
    f = (0,1,0,2,3) if phase == "strong" else (0,1,2,3)
    edges = Counter()
    for column,p in law.items():
        a,b,c,d = map(f.__getitem__,column)
        edges[(a,b),(c,d)] += p
    left,right = Counter(),Counter()
    for (a,b),p in edges.items():
        left[a] += p
        right[b] += p
    # For either orientation these are subprobabilities. This simple choice
    # gives a certificate directly from the known four-word histogram.
    prices = {(a,b):p/max(left[a],right[b]) for (a,b),p in edges.items()}
    for a in left:
        assert sum(v for (i,_),v in prices.items() if i==a) <= 1
    for b in right:
        assert sum(v for (_,j),v in prices.items() if j==b) <= 1
    return linear(*[(p,rect.log_bounds(1/prices[e])) for e,p in edges.items()])


def symmetric_histogram(phase,groups):
    chart = rect.CHART[phase]
    # The hidden variable is the initial ordinary cycle edge. Reverse the fine
    # chart with a uniform prior, then take four independent draws given that edge.
    output_mass = [sum(F(1,7*len(row)) for row in chart if y in row) for y in range(4)]
    edge_rows = []
    for a in range(7):
        fine = [sum(F(1,2*len(chart[v])) for v in (a,(a+1)%7) if y in chart[v])
                for y in range(4)]
        row = [sum(fine[y]/(7*len(chart[v])*output_mass[y]) for v in group for y in chart[v])
               for group in groups]
        assert sum(row) == 1
        if phase == "strong":
            assert 2*row[2] == row[0]+row[1]
        edge_rows.append(row)
    law = {x:sum(prod(row[g] for g in x) for row in edge_rows)/7
           for x in product(range(len(groups)),repeat=4)}
    law = {x:p for x,p in law.items() if p}
    pair = Counter()
    for (a,b,_,_),p in law.items():
        pair[tuple(sorted((a,b)))] += p
    assert pair == rect.phase_data(phase)[1]
    assert all(law[x] == law[tuple(sorted(x))] for x in law)
    if phase == "strong":
        for length in range(4):
            rows = defaultdict(Counter)
            for x,p in law.items():
                rows[x[:length]][x[length]] += p
            assert all(2*r[2] == r[0]+r[1] for r in rows.values())
    multiplicity = linear(*[(F(len(g),7),rect.log_bounds(len(g))) for g in groups])
    return linear((1,ent(law)),(4,multiplicity))


def replay():
    cert = json.loads((HERE/"whole-word-rectangle-certificate.json").read_text())
    # The construction needs the actual five-site code, not just its stated size.
    seed = json.loads((HERE.parent/"phase-patterns"/"seed367.json").read_text())
    assert len(seed) == len(set(map(tuple,seed))) == 367
    assert all(len(x)==5 and all(isinstance(a,int) and 0<=a<7 for a in x) for x in seed)
    assert all(any((a-b)%7 not in (0,1,6) for a,b in zip(x,y)) for x,y in combinations(seed,2))
    total = defaultdict(lambda:ZERO)
    phases = {}
    for phase,frequency in (("weak",F(1,16)),("strong",F(15,16))):
        groups,law = phase_law(phase,cert)
        bounds,phases[phase] = shared_pair_statistics(phase,groups,law)
        bounds["block"] = pair_block_bound(phase,law)
        bounds["symmetric_h4"] = symmetric_histogram(phase,groups)
        for name,value in bounds.items():
            total[name] = linear((1,total[name]),(frequency,value))

    log7 = rect.log_bounds(7)
    b_over_seven = linear((F(22,112),rect.log_bounds(2)),(-F(90,112),rect.log_bounds(3)))
    B = linear((1,log7),(1,b_over_seven))
    seed_over_B = linear((F(1,5),rect.log_bounds(367)),(-1,B))
    R3 = linear((1,total["h3"]),(3,b_over_seven))
    R = linear((1,total["h4"]),(4,b_over_seven))
    A = linear((1,R),(-1,R3))
    critical_forks = linear((2,R),(-1,B))
    critical_six = linear((1,critical_forks),(-1,A))
    forks_upper = linear((1,R),(1,total["reverse"]),(-1,B))
    count_six = linear((2,R3),(6,seed_over_B),(-1,total["mutual"]))
    local = linear((2,A),(-1,B),(1,total["mutual"]))
    common_upper = total["shared_loss"]
    entropy_formula = linear((1,local),(1,total["slack"]))
    assert max(common_upper[0],entropy_formula[0]) <= min(common_upper[1],entropy_formula[1])
    assert max(common_upper[1],entropy_formula[1])-min(common_upper[0],entropy_formula[0]) < F(1,10**18)
    common_expectation = linear((1,local),(1,seed_over_B))
    seven_expectation = linear((1,count_six),(1,common_expectation))
    actual_six = linear((1,seven_expectation),(-1,common_upper))
    symmetric_R = linear((1,total["symmetric_h4"]),(4,b_over_seven))
    symmetric_forks = linear((2,symmetric_R),(-1,B))
    assert actual_six[0] > rect.log_bounds(F(617907,1000))[1] > critical_six[1]
    # Leave a strict margin above 2.22 for the fixed role headers.
    assert common_expectation[0] > rect.log_bounds(F(2221,1000))[1]
    assert seed_over_B[1] < 0
    assert linear((1,R3),(2,B))[1] < critical_six[0]
    assert linear((1,R),(2,B))[1] < critical_forks[0]
    assert forks_upper[0] >= critical_forks[1]
    values = {"forks_forced_at_B":critical_forks,"all_forks_upper":forks_upper,
              "unweighted_shared_six_tuples_forced_at_B":critical_six,
              "seed_six_tuples_with_an_ambient_extension":count_six,
              "seed_six_tuples_with_at_least_2_22_to_n_common_codewords":actual_six,
              "seed_seven_tuple_lower":seven_expectation,
              "seed_mean_extensions_for_specified_six_type":common_expectation,
              "max_extensions_for_specified_seven_type":common_upper,
              "grouped_triples_per_nearly_full_shared_list":total["hidden"],
              "distinct_near_maximal_lists_forced_at_B":linear((1,R3),(-1,total["hidden"])),
              "complete_adjacent_pair_blocks_upper":total["block"],
              "adjacent_pair_blocks_required_at_B":linear((1,R),(-1,total["block"])),
              "symmetric_four_word_ceiling_and_threshold":symmetric_R,
              "symmetric_fixed_shared_word_exact_degree":linear((1,symmetric_R),(-1,B)),
              "symmetric_forks_ceiling_and_threshold":symmetric_forks}
    return {"phases":phases,"rates":{k:rect.bracket(*z,digits=6) for k,z in values.items()},
            "shared_pool_loss_per_different_coarse_prediction_at_least":"1/(8*10^22) nat",
            "construction":"367 independent words in five coordinates; all 21 header pairs separate"}


if __name__ == "__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True))
