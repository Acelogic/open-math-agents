"""End-to-end replay of shared path observations, rooted codes and their rate bounds."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import rotation_packets as packets

repair = packets.repair
V = range(7)


def balanced_prefixes():
    # Every emitted word is accepted by the same three repetitions of a path
    # observation. Each of the three disjoint pairs can independently swap.
    block_output = (0, 0, 2, 2, 4, 4, 5)
    blocks = []
    for mask in product(range(2), repeat=3):
        block = []
        for i, b in enumerate(mask):
            block.extend((2*i+b, 2*i+1-b))
        block.append(6)
        blocks.append(tuple(block))
    prefixes = [a+b+c for a,b,c in product(blocks, repeat=3)]
    assert len(prefixes) == len(set(prefixes)) == 512
    for prefix in prefixes:
        assert all(x in repair.EDGES[e] for x,e in zip(prefix, block_output*3, strict=True))
        assert set(Counter(prefix).values()) == {3}
    return prefixes


def witnessed_cell():
    prefixes = balanced_prefixes()
    root = (0,)*8
    fibers = {prefixes[0]: [root]}
    for label, support in enumerate(combinations(range(8),4), 1):
        # A coordinate here represents an entire balanced seven-letter rotation.
        leaves = [tuple(1 if j in plus else -1 if j in support else 0 for j in range(8))
                  for plus in combinations(support,2)]
        fibers[prefixes[label]] = leaves
    def suffix(word):
        return tuple((i+v)%7 for v in word for i in V)
    lifted = {x:suffix(x) for part in fibers.values() for x in part}
    assert len(lifted) == sum(map(len,fibers.values())) == 421
    assert all(set(Counter(y).values()) == {8} for y in lifted.values())
    close_pairs = 0
    for (x,a),(y,b) in combinations(lifted.items(),2):
        if any(abs(s-t) == 2 for s,t in zip(x,y)):
            assert any(not repair.near(i,j) for i,j in zip(a,b))
        else:
            assert all(repair.near(i,j) for i,j in zip(a,b))
            assert {frozenset((i,j)) for i,j in zip(a,b) if i!=j} == set(repair.EDGES)
            close_pairs += 1
    p = F(4,5)
    guessed = 0
    for part in list(fibers.values())[1:]:
        assert all(any(abs(s-t) == 2 for s,t in zip(x,y)) for x,y in combinations(part,2))
        for x in part:
            forward,backward,_ = packets.counts(lifted[root],lifted[x])
            assert forward == backward == [2]*7
        for guess in product((-1,1),repeat=8):
            charge = F(0)
            successes = 0
            for x in part:
                errors = 7*sum(s!=g for s,g in zip(x,guess) if s)
                charge += p**(28-errors)*(1-p)**errors
                successes += 5*errors <= 28
            assert charge <= 1
            assert successes**5 * (p**4*(1-p))**28 <= 1
            guessed += 1
    return {"prefix_sites":21,"suffix_sites":56,"available_prefixes":len(prefixes),
            "used_prefixes":len(fibers),"raw_words":len(lifted),
            "suffix_pairs_checked":comb(len(lifted),2),"ordinary_confusable_pairs":close_pairs,
            "ordinary_classes_at_center":70,"partners_per_class":6,
            "directed_uses_per_edge_at_center":2,"class_prediction_tests":guessed}


def local_factors():
    # Exhaust all signed words on one group of 8 identical center letters,
    # with two changes in each direction. The isolated endpoint sign is +.
    words = [(sum(1<<i for i in pos), sum(1<<i for i in neg))
             for pos in combinations(range(8),2)
             for neg in combinations([i for i in range(8) if i not in pos],2)]
    assert len(words) == 420
    full_support = 15
    ordinary = [(p,m) for p,m in words if p|m == full_support]
    assert len(ordinary) == comb(4,2)
    orientations = range(1<<8)
    def compatible(w,s):
        p,m = w
        return p & ~s == 0 and m & s == 0
    assert all(sum(compatible(w,s) for s in orientations) == 2**4 for w in words)
    assert all(sum(compatible(w,s) for w in ordinary) <= 1 for s in orientations)
    endpoint = {}
    for pair in words:
        endpoint.setdefault(pair[0],pair)
    assert len(endpoint) == comb(8,2)
    assert all(p!=q for (p,_),(q,_) in combinations(endpoint.values(),2))
    return {"group_length":8,"positive_changes":2,"negative_changes":2,
            "conditional_words":len(words),"ordinary_fixed_support_code":len(ordinary),
            "zero_error_endpoint_code":len(endpoint),"ordinary_clique_outputs":2**8}


def paired_cycles():
    groups = [[tuple(1 if i in plus else -1 if i in support else 0 for i in range(8))
               for plus in combinations(support,2)] for support in combinations(range(8),4)]
    paired = canonical = cycles = covered = biggest = 0
    for left,right in combinations(groups,2):
        adj = [{j for j,y in enumerate(right) if
                sorted(b-a for a,b in zip(x,y)) == [-1,-1,0,0,0,0,1,1]} for x in left]
        if not any(adj):
            continue
        paired += 1
        canonical += sum(map(len,adj))
        cyclic_edges = set()
        for i,k in combinations(range(len(left)),2):
            for j,h in combinations(adj[i]&adj[k],2):
                cycles += 1
                cyclic_edges.update(product((i,k),(j,h)))
        covered += len(cyclic_edges)
        for size in range(1,len(left)+1):
            for subset in combinations(adj,size):
                biggest = max(biggest,size*len(set.intersection(*subset)))
    assert (paired,canonical,cycles,covered,biggest)==(1260,12600,2520,10080,4)
    # Both dictionaries use their own two active positions in each letter
    # group. Each cross pair has exactly two forward and two backward uses
    # of each of the seven edges, so the entire rectangle passes every cut.
    def dictionary(start):
        return [tuple((v+(signs[v] if j==start else -signs[v] if j==start+1 else 0))%7
                      for v in V for j in range(8)) for signs in product((-1,1),repeat=7)]
    left,right = dictionary(0),dictionary(2)
    for side in (left,right):
        assert all(set(Counter(w).values())=={8} for w in side)
        assert all(any(not repair.near(i,j) for i,j in zip(x,y)) for x,y in combinations(side,2))
    for x,y in product(left,right):
        assert all(repair.near(i,j) for i,j in zip(x,y))
        p,m,_ = packets.counts(x,y)
        assert p == m == [2]*7
    return {"candidate_class_pairs":comb(len(groups),2),"pairs_with_canonical_edges":paired,
            "canonical_edges":canonical,"four_cycles":cycles,"edges_on_four_cycles":covered,
            "largest_complete_rectangle_area_in_label_pair":biggest,
            "separate_complete_rectangle_shape":[len(left),len(right)],
            "complete_rectangle_edges_with_verified_type":len(left)*len(right)}


def weighted_grid():
    # For each four-site observation, query and tilt combination, collect the
    # actual weights of every checksum record and compare its branching bound.
    alphabet = ((0,0),(1,1),(2,2),(0,1),(1,2),(2,0))
    bins = (0,0,1,1,0,1)
    tests = (((0,),0,1), ((1,),2,1), ((0,1),1,F(201,200)),
             ((1,2),1,F(199,200)), ((1,2),0,1))
    meter = []
    limits = []
    for prefix,x,tilt in tests:
        weights = []
        for a,y in alphabet:
            w = 1 if x==y else F(11,20)*tilt**(x==1 and y==2) if repair.near(x,y) else 0
            scaled = F(4000*w) if a in prefix else F(0)
            assert scaled.denominator == 1
            weights.append(int(scaled))
        meter.append(weights)
        limits.append(max(sum(w for w,b in zip(weights,bins) if b==k) for k in range(2)))
    def record(symbols):
        result = 0
        for (i,j),u in zip(product(range(2),repeat=2),symbols):
            result ^= (alphabet[u][0]%2) << (3*i+j+1)
            result ^= bins[u] << (3*(i+1)+j)
        return result
    records = {symbols:record(symbols) for symbols in product(range(6),repeat=4)}
    for obs in product(range(len(tests)),repeat=4):
        actual = Counter()
        choices = [[u for u,v in enumerate(meter[t]) if v] for t in obs]
        for symbols in product(*choices):
            actual[records[symbols]] += prod(meter[t][u] for t,u in zip(obs,symbols))
        assert max(actual.values(),default=0) <= prod(limits[t] for t in obs)
    return {"physical_configurations":len(records),"distinct_records":len(set(records.values())),
            "full_observation_and_tilt_tests":len(tests)**4}


def rates():
    log,linear,s = repair.log,repair.linear,repair.s
    ilog = repair.shared.log_interval
    mult = packets.interval_product
    theta = repair.shared.theta_bounds()
    beta = tuple((7/t-1)/2 for t in reversed(theta))
    q = tuple(1-t/7 for t in reversed(theta))
    u = s.times(F(1,14),q)
    tau,delta = F(13,25),F(1,2500)
    assert q[0]-14*delta > tau
    loga = linear((F(4,7),log(4)),(F(3,7),log(3)))
    b,t = ilog(*beta),ilog(*theta)
    m = linear((1,loga),(-1,t))
    s.seed_slices()
    c0 = s.times(F(1,5),log(367))
    r = linear((1,loga),(-1,c0))
    def tilted(sign):
        tilt = 1+F(sign,200)
        factor = tuple(sorted(1+x*(tilt-1)/2 for x in q))
        edge = tuple(x+sign*delta for x in u)
        # The cell load stays above the floor before the Chernoff division.
        raw = linear((1,m),(F(1,7),ilog(*factor)))
        assert raw[0] > 0
        return linear((1,raw),(-1,mult(edge,log(tilt))))
    down,up = tilted(-1),tilted(1)
    entropy = s.binary(F(1,5))
    success = linear((1,b),(1,entropy))
    guess = linear((1,r),(1,log(F("1.02"))),(tau,success))
    few = linear((1,r),(1,log(F("1.33"))),(tau,b))
    poor = tuple(max(i) for i in zip(down,up,guess,few,log(F("1.065"))))
    assert success[1] < 0 and poor[1] < m[0]
    rich = linear((1,c0),(-1,t),(-tau,b))
    criterion = linear((1,t),(1,log(F("1.35"))),(tau,b))
    assert log(F("1.33"))[1] < rich[0] and c0[1] < criterion[0] < criterion[1] < t[0]
    ordinary = mult(q,log(2))
    half = s.times(F(1,2),q)
    assert 0 < half[0] <= half[1] < F(1,2)
    h = (s.binary(half[0])[0],s.binary(half[1])[1])
    path = linear((F(5,7),ordinary),(F(2,7),h))
    first_labels = linear((1,path),(-1,ordinary))
    d = s.times(-1,mult(q,b))
    assert first_labels[1] < log(F("1.064"))[0] < log(F("1.064"))[1] < m[0]
    assert r[1] < log(F("1.086"))[0] and d[1] < log(F("1.4"))[0]
    assert log(F("1.086")*F("1.4"))[1] < path[0]
    guess_count = linear((1,log(F("1.02"))),(1,mult(q,entropy)))
    assert guess_count[1] < d[0]
    degree_seed = linear((1,c0),(-1,t),(1,d))
    ratio8 = linear((F(1,4),t),(-1,d))
    ratio10 = linear((F(1,5),c0),(-1,degree_seed))
    cycle_threshold = linear((F(4,3),t),(-F(4,3),d))
    assert ratio8[1] < log(F("0.991"))[0] and ratio10[1] < log(F("0.947"))[0]
    assert c0[1] < cycle_threshold[0] < cycle_threshold[1] < t[0]
    rectangle = s.times(F(1,2),ordinary)
    load_seed = linear((1,degree_seed),(-1,rectangle))
    load_eq = linear((1,d),(-1,rectangle))
    assert log(F("1.115"))[1] < load_seed[0] < load_seed[1] < load_eq[0]
    load_cap = linear((1,t),(1,log(F("1.12"))),(1,rectangle),(-1,d))
    assert c0[1] < load_cap[0] < load_cap[1] < cycle_threshold[0]
    bases = {"full_path":loga,"target_theta":t,"known_seed":c0,"cell_energy":m,
             "max_prefix_class_rate":r,"tilt_lower_tail":down,"tilt_upper_tail":up,
             "prediction_mass":guess,"few_partners_mass":few,
             "exceptional_size":linear((1,t),(1,poor)),
             "unconditional_partners_limit_at_052":rich,"conditional_upper_at_135":criterion,
             "one_center_ordinary":ordinary,"one_center_cut_path":path,
             "initial_star_colors":first_labels,"required_classes_at_equality":m,
             "required_partners_at_equality":d,"required_star_at_equality":linear((1,m),(1,d)),
             "covered_partners_per_class_at_mean_type":guess_count,
             "paired_mean_degree_from_seed":degree_seed,"girth_gt8_fraction_at_equality":ratio8,
             "girth_gt10_fraction_from_seed":ratio10,"eight_cycle_threshold":cycle_threshold,
             "balanced_biclique_side":rectangle,"rectangle_load_from_seed":load_seed,
             "rectangle_load_at_equality":load_eq,"conditional_upper_at_load_112":load_cap}
    return {"bases":{name:s.rect.bracket(*val,digits=9) for name,val in bases.items()},
            "changed_fraction":repair.fixed_point_bounds(q,10),
            "directed_edge_fraction":repair.fixed_point_bounds(u,10),
            "rotation_coverage_lower":repair.fixed_point_bounds(tuple(x-14*delta for x in q),10)}


if __name__ == "__main__":
    print(json.dumps({"shared_prefix_cell":witnessed_cell(),"single_group":local_factors(),
                      "paired_cycle_graphs":paired_cycles(),
                      "weighted_checksum":weighted_grid(),"rates":rates()},indent=2))
