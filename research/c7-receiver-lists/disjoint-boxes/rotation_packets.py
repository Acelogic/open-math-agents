"""Exact replay for balanced rotations, sparse edge slices, and certificate rates."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import one_edge_repair as repair

V = tuple(range(7))
PLUS = tuple((i+1) % 7 for i in V)
MINUS = tuple((i-1) % 7 for i in V)


def counts(x, y):
    assert len(x) == len(y)
    table = Counter(zip(x, y))
    return ([table[i,PLUS[i]] for i in V], [table[PLUS[i],i] for i in V],
            [table[i,i] for i in V])


def reconstruct(d, plus, minus, loops):
    forward, backward = min(plus), min(minus)
    residual = [p-forward for p in plus]
    assert residual == [m-backward for m in minus] and min(residual) == 0
    cut = residual.index(0)
    layers = [list(V) for _ in range(d-forward-backward)]
    previous = set()
    for j in range(1,7):
        edge = (cut+j) % 7
        colors = [i for i in range(len(layers)) if i not in previous][:residual[edge]]
        assert len(colors) == residual[edge]
        for i in colors:
            layers[i][edge], layers[i][PLUS[edge]] = PLUS[edge], edge
        previous = set(colors)
    layers = [PLUS]*forward + [MINUS]*backward + layers
    assert all(sorted(layer) == list(V) for layer in layers)
    rows = [Counter(layer[i] for layer in layers) for i in V]
    assert all((rows[i][PLUS[i]], rows[i][MINUS[i]], rows[i][i]) ==
               (plus[i], minus[MINUS[i]], loops[i]) for i in V)
    return forward+backward


def transition_tables():
    sizes = {}
    for d in range(1,5):
        total = rich = 0
        for winding in range(-d,d+1):
            h = d-abs(winding)
            for b in product(range(h+1), repeat=7):
                two = [b[i]+b[MINUS[i]] for i in V]
                if max(two) > h:
                    continue
                plus = [x+max(0,winding) for x in b]
                minus = [x+max(0,-winding) for x in b]
                loops = [h-v for v in two]
                packet_count = reconstruct(d,plus,minus,loops)
                assert packet_count == min(a+c for a,c in zip(plus,minus))
                assert 64*(prod(plus)+prod(minus)) >= packet_count**7
                total += 1
                rich += packet_count > 0
        sizes[str(d)] = {"balanced_tables":total,"all_edge_tables":rich}
    return sizes


def check_permutations():
    near = [p for p in permutations(V) if all(repair.near(i,p[i]) for i in V)]
    surviving = []
    for p in near:
        a,b,_ = counts(V,p)
        if all(u+v > 0 for u,v in zip(a,b)):
            surviving.append(p)
        else:
            assert all(p[p[i]] == i for i in V)
    assert set(surviving) == {PLUS,MINUS} and len(near) == 31
    return {"permutations":factorial(7),"ordinary_neighbors_including_self":len(near),
            "all_cut_neighbors":len(surviving),"rotation_orbits":factorial(7)//7}


def check_slices():
    beta, attenuation = F(11,20), F(19,20)
    path = [beta,beta,beta*attenuation,beta*attenuation,beta,beta]
    minors = [F(1),F(1)]
    for w in path:
        minors.append(minors[-1]-w*w*minors[-2])
    assert all(v > 0 for v in minors)
    fixed = [x for x in permutations(V) if all((x[i]-i) % 2 == 0 for i in V)]
    rotations = [tuple((x+i)%7 for i in V) for x in V]
    products = [x+y for x,y in product(rotations,repeat=2)]
    outputs = []
    for words in (fixed, products):
        n = len(words[0])
        total = Counter()
        received = Counter()
        for x,y in product(words,repeat=2):
            if not all(repair.near(i,j) for i,j in zip(x,y)):
                continue
            swapped = tuple(k for k,(i,j) in enumerate(zip(x,y)) if {i,j} == {0,6})
            assert x == y or swapped
            h = sum(i != j for i,j in zip(x,y))
            total[len(swapped)] += beta**h
            received[swapped] += prod(path[min(i,j)] for i,j in zip(x,y)
                                      if i!=j and {i,j}!={0,6})
        for slot, charge in received.items():
            root_count = sum(all(x[i] in (0,6) for i in slot) for x in words)
            assert charge <= root_count
        for r, charge in total.items():
            assert charge <= len(words)*attenuation**(-2*(n//7))*beta**r*comb(2*(n//7),r)
        outputs.append({"sites":n,"words":len(words),"ordered_pairs_checked":len(words)**2,
                        "slice_sets_with_positive_mass":len(received),
                        "ordinary_weight_by_crossing_count":{str(r):str(v) for r,v in sorted(total.items())}})
    return outputs


def check_sign_tests():
    # For a guessed coordinatewise difference, collect equal predictions
    # into complete sevens and keep each residual site as a singleton.
    beta, mix = F(11,20),F(17,20)
    gain = 1+mix*(beta**-6-1)
    n, cases = 21, 0
    templates = [(1,)*n, tuple((i%3)-1 for i in range(n)), (1,)*10+(-1,)*8+(0,)*3]
    for template in templates:
        blocks, leftovers = [], []
        for sign in (-1,0,1):
            indices = [i for i,value in enumerate(template) if value == sign]
            end = len(indices)//7*7
            blocks.extend(indices[j:j+7] for j in range(0,end,7))
            leftovers.extend(indices[end:])
        assert len(leftovers) <= 18
        for errors in range(3):
            for changed in combinations(range(n),errors):
                alternatives = [[s for s in (-1,0,1) if s != template[i]] for i in changed]
                for replacement in product(*alternatives):
                    actual = list(template)
                    for i,s in zip(changed,replacement):
                        actual[i] = s
                    types = [{actual[i] for i in block} for block in blocks]
                    pure = sum(t in ({1},{-1}) for t in types)
                    mixed = sum(len(t)>1 for t in types)
                    h = sum(s != 0 for s in actual)
                    assert mixed <= errors and 7*(pure+errors) >= h-len(leftovers)
                    ratio = gain**pure * (1-mix)**mixed
                    assert ratio**7 >= gain**(h-len(leftovers)-7*errors)*(1-mix)**(7*errors)
                    cases += 1
    # For a uniform raw word and equally likely positive and negative
    # changes, twirling the seven-site orbit test preserves only two
    # signs on full support, and no intermediate nonempty supports.
    twirl = {}
    for k in range(8):
        scores = []
        for signs in product((-1,1), repeat=k):
            change = (*signs, *((0,)*(7-k)))
            scores.append(F(1) if k == 0 else beta if len(set(change)) == 1 else F(0))
        mean = sum(scores)/len(scores)
        assert mean <= beta**k
        twirl[str(k)] = str(mean)
    pair_type = ([1]*7,[1]*7,[2]*7)
    assert reconstruct(4,*pair_type) == 2
    exact_mass = F(factorial(28),2**7) * F(1,14)**14 * F(1,28)**14
    assert exact_mass >= F(1,29**21)
    return {"raw_sites":n,"templates":len(templates),"nearby_sign_words_checked":cases,
            "averaged_orbit_gram_by_support_size":twirl,"uniform_joint_type_at_28":str(exact_mass)}


def check_prefix_revelation():
    beta = F(11,20)
    rotations = [tuple((a+i)%7 for i in V) for a in V]
    words = [x+rotations[b] for x in rotations for b in (0,2,4)]
    fibers = {a:[x[1:] for x in words if x[0] == a] for a in V}
    def entry(x,y):
        return prod(1 if a==b else beta if repair.near(a,b) else 0 for a,b in zip(x,y))
    for part in fibers.values():
        assert len(part) == 3 and all(not entry(x,y) for x,y in combinations(part,2))
    edges = 0
    for x,y in combinations(words,2):
        if entry(x,y):
            assert x[0] != y[0] and repair.near(x[0],y[0])
            edges += 1
    full = sum(entry(x,y) for x,y in product(words,repeat=2))
    sliced = sum(entry((a,),(b,)) * sum(entry(x,y) for x,y in product(fibers[a],fibers[b]))
                 for a,b in product(V,repeat=2))
    assert full == sliced and full <= len(words)*(1+2*beta)
    return {"balanced_words":len(words),"revealed_sites":1,"physical_sites":14,
            "ordinary_edges_hit":edges,"ordinary_independent_words_per_fiber":3,
            "ordinary_gram_sum_equals_prefix_decomposition":str(full)}


def interval_product(x,y):
    z = [a*b for a,b in product(x,y)]
    return min(z),max(z)


def divide(x,y):
    assert y[0] > 0
    return interval_product(x,(1/y[1],1/y[0]))


def rate_bounds():
    log, linear, s = repair.log,repair.linear,repair.s
    log_interval = repair.shared.log_interval
    theta = repair.shared.theta_bounds()
    beta = ((7/theta[1]-1)/2, (7/theta[0]-1)/2)
    lo,hi = (u*u for u in beta)
    tsq = ((1-2*hi)/(2*hi*(1-lo)), (1-2*lo)/(2*lo*(1-hi)))
    t = (repair.shared.sqrt_bounds(tsq[0])[0], repair.shared.sqrt_bounds(tsq[1])[1])
    assert 0 < t[0] < t[1] < 1 and 0 < beta[0] < beta[1] < 1
    logtheta,logbeta,logt = (log_interval(*q) for q in (theta,beta,t))
    loga = linear((F(4,7),log(4)),(F(3,7),log(3)))
    threshold = linear((1,loga),(-1,logtheta))
    cutoff = F(1,70)
    sparse = linear((-F(2,7),logt),(F(2,7),s.binary(F(7,2)*cutoff)),(cutoff,logbeta))
    assert sparse[1] < threshold[0] and F(1,20) < beta[0]/(1+beta[0])
    exceptional_sparse = linear((1,logtheta),(1,sparse))
    partners = linear((1,threshold),(-7*cutoff,logbeta))
    exceptional_degree = linear((1,logtheta),(1,log(F(113,100))),(7*cutoff,logbeta))
    assert exceptional_degree[1] < loga[0] and exceptional_sparse[1] < exceptional_degree[0]
    eta = F(factorial(7),64*70**7)
    # Side-channel cost at the verified 367-word five-site lower bound.
    s.seed_slices()
    logseed = s.times(F(1,5),log(367))
    side = divide(linear((1,loga),(-1,logseed)),linear((1,log(7)),(-1,logseed)))
    theta_side = divide(threshold,linear((1,log(7)),(-1,logtheta)))
    prefix_edge = interval_product(theta_side,divide((2*beta[0],2*beta[1]),
                                              (7*(1+2*beta[0]),7*(1+2*beta[1]))))
    assert cutoff-prefix_edge[1] > F(3,400)
    suffix_degree = s.times(-F(21,400),logbeta)
    logcost = interval_product(side,linear((1,log(7)),(-1,logtheta)))
    floor = linear((1,loga),(-1,logcost))
    assert logseed[1] < floor[0] < floor[1] < logtheta[0]
    gain = (beta[1]**-6, beta[0]**-6)
    mixing, error = F(17,20),F(1,500)
    mixture_gain = tuple(1+mixing*(x-1) for x in gain)
    robust = linear((cutoff-error,log_interval(*mixture_gain)),(error,log(1-mixing)))
    exact_gain = s.times(cutoff,log_interval(*gain))
    menu = linear((1,robust),(1,logseed),(-1,logtheta))
    assert menu[0] > log(F(1019,1000))[1]
    after_menu = linear((1,loga),(1,log(F(1019,1000))),(-1,menu))
    assert after_menu[1] < exceptional_degree[0]
    return {"growth_bases":{key:s.rect.bracket(*v,digits=8) for key,v in
              {"path":loga,"spectral_energy":threshold,"sparse_energy":sparse,
               "exceptional_sparse":exceptional_sparse,"exceptional_degree":exceptional_degree,
               "degree_cutoff_limit":partners,"whole_theta_floor_from_seed":floor,
               "exact_sign_gain":exact_gain,"robust_sign_gain":robust,"robust_menu_floor_from_seed":menu,
               "exceptional_from_menu":after_menu,"cross_suffix_count_factor":suffix_degree}.items()},
            "central_edge_attenuation":repair.fixed_point_bounds(t),
            "side_fraction_from_seed":repair.fixed_point_bounds(side),
            "strict_gap_revealed_fraction_threshold":repair.fixed_point_bounds(theta_side,10),
            "typical_undirected_prefix_edge_per_full_site":repair.fixed_point_bounds(prefix_edge),
            "one_block_capture_lower_bound":str(eta)}


if __name__ == "__main__":
    print(json.dumps({"transitions":transition_tables(),"seven_sites":check_permutations(),
                      "exact_slice_checks":check_slices(),"sign_patch":check_sign_tests(),
                      "prefix_revelation":check_prefix_revelation(),
                      "rates":rate_bounds()},indent=2))
