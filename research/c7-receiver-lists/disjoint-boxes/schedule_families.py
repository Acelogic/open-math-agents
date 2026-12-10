"""Exact rates for distinct seven-cycle schedules and the words serving them."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
import json
from math import comb, lcm
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import saturated_roots as roots
import shared_fourth_words as shared
import whole_word_rectangles as rect


A = F(3,28)
SIX = F(1,7)
COARSER = F(5,48)
W = F(1,16)
S = F(15,16)
UNIFORM = (SIX,)*7
LOG7 = rect.log_bounds(7)
LOG2 = rect.log_bounds(2)
B_OVER_7 = shared.linear((F(22,112),LOG2),(-F(90,112),rect.log_bounds(3)))
B = shared.linear((1,LOG7),(1,B_OVER_7))


def times(q,value):
    return shared.linear((q,value))


def plus(*values):
    return shared.linear(*[(1,v) for v in values])


def binary(p):
    return roots.entropy((p,1-p))


def close(a,b):
    assert max(a[0],b[0]) <= min(a[1],b[1])
    assert max(a[1],b[1])-min(a[0],b[0]) < F(1,10**18)


def pair_channel(phase):
    posterior = roots.overlap.channels(phase)[0]
    return [[sum(x*y for x,y in zip(a,b)) for b in posterior] for a in posterior]


def check_native_phase_row(phase,row):
    assert sum(row)==1
    if phase=="strong":
        assert 2*row[4]==row[0]+row[2] and row[1]==row[3]==row[5]
    else:
        assert len({row[x] for x in (0,2,4,6)})==1


def strong_root(z):
    assert 0<=z<=SIX
    d = 1-z
    return plus(times(d,roots.entropy((3*SIX/d,3*SIX/d,(SIX-z)/d))),times(2*SIX,LOG2))


def counts():
    root=times(S,strong_root(A))
    root_known = shared.ZERO
    candidate = shared.ZERO
    rooted_candidate = shared.ZERO
    adj = shared.ZERO
    four = shared.ZERO
    for phase,freq in (("weak",W),("strong",S)):
        trans = pair_channel(phase)
        for p,x,y in roots.profile_rows(phase):
            check_native_phase_row(phase,x)
            check_native_phase_row(phase,y)
            root_known = plus(root_known,times(freq*p,roots.entropy(x)))
            candidate = plus(candidate,times(freq*p,roots.entropy(y)))
            for v,mass in enumerate(y):
                if mass:
                    reverse = tuple(x[i]*trans[i][v]/mass for i in range(7))
                    check_native_phase_row(phase,reverse)
                    rooted_candidate = plus(rooted_candidate,times(freq*p*mass,roots.entropy(reverse)))
        for row in trans:
            check_native_phase_row(phase,row)
            adj = plus(adj,times(freq/7,roots.entropy(row)))
        four = plus(four,times(freq,shared.symmetric_histogram(phase,rect.GROUPS[phase])))
    close(plus(root_known,B_OVER_7),root)
    gamma = plus(B_OVER_7,candidate)
    beta = plus(B_OVER_7,rooted_candidate)
    G = plus(B_OVER_7,adj)
    D = shared.linear((1,four),(4,B_OVER_7),(-1,B))
    Q = shared.linear((1,D),(-1,G))
    close(plus(root,G),plus(gamma,beta))
    weak = roots.entropy((F(4,7),SIX,SIX,SIX))
    t = 2*A-SIX
    assert A*A<t<A
    kappa = shared.linear((W,weak),(S,binary(A)),(-S*A,binary(t/A)),
                          (-S*(1-A),binary((A-t)/(1-A))))
    subset = shared.linear((W,weak),(S,binary(t)),(-S*A,binary(t/A)))
    required_for_total = shared.linear((1,B),(-1,root))
    assert kappa[1]<subset[0] and subset[1]<required_for_total[0]
    service = shared.linear((1,kappa),(1,gamma),(-1,B))
    assert service[0]>0
    weak_rows=roots.profile_rows("weak")
    weak_given_y=shared.linear((1,weak),(-1,LOG7),
                              *[(p,roots.entropy(q)) for p,_,q in weak_rows])
    pin_law=roots.profile_rows("strong")[0][2]
    pin_frequencies=[A*q/SIX for q in pin_law]
    active_sites=SIX*sum(v>0 for v in pin_frequencies)
    pin_entropy=shared.linear(*[(SIX,binary(v)) for v in pin_frequencies])
    def plotkin_capacity(weak_cost,mask_cost,active,noise,frequencies):
        # In each active letter class take two parts with mark probabilities
        # noise and 1-noise; the average remains the actual pin frequency.
        for f in frequencies:
            if f:
                center=(f-noise)/(1-2*noise)
                assert 0<=center<=1 and center*(1-noise)+(1-center)*noise==f
        assert active*noise*(1-noise)<SIX-A
        exponent=shared.linear((W,weak_cost),(S,mask_cost),(-S*active,binary(noise)))
        monochrome_cap=(SIX-A)/(SIX-A-active*noise*(1-noise))
        return exponent,monochrome_cap
    unconditional,k0=plotkin_capacity(weak,binary(A),F(1),F(1,27),(A,))
    by_y,k1=plotkin_capacity(weak_given_y,pin_entropy,active_sites,F(1,23),pin_frequencies)
    assert k0==729 and k1==529
    elementary=shared.linear((1,G),(-1,beta))
    assert unconditional[1]<subset[0] and by_y[1]<elementary[0] and service[1]<by_y[0]
    overlap = times(S,strong_root(SIX))
    # At 28 sites the two pin sets have size 3 and at most four sites can be six.
    fixed = frozenset(range(3))
    observed = Counter(len(fixed.intersection(a)) for a in combinations(range(28),3))
    assert observed == {i:comb(3,i)*comb(25,3-i) for i in range(4)}
    assert sum(v for i,v in observed.items() if i>=2)==76
    assert (SIX-A)/(1-A)==F(1,25)
    return {"fixed_schedule_roots":root,"all_six_positions_known_roots":overlap,
            "geometrically_incompatible_schedules_forced":kappa,
            "incompatible_schedules_submask_bound":subset,
            "geometrically_incompatible_schedules_packing_upper":unconditional,
            "schedules_required_for_root_count_only":required_for_total,
            "true_neighbors_of_a_root":G,"extensions_of_a_root_candidate_pair":Q,
            "candidates_in_one_schedule":gamma,"roots_per_candidate_in_one_schedule":beta,
            "candidates_serving_many_incompatible_schedules":shared.linear((1,kappa),(1,gamma),(-1,by_y)),
            "incompatible_schedules_per_such_candidate":service,
            "incompatible_schedules_per_candidate_elementary_ceiling":elementary,
            "incompatible_schedules_per_candidate_packing_ceiling":by_y,
            "weak_schedule_entropy":weak}


@lru_cache(maxsize=None)
def seed_slices():
    seed=json.loads((HERE.parent/"phase-patterns"/"seed367.json").read_text())
    assert len(seed)==len(set(map(tuple,seed)))==367
    assert all(len(v)==5 and all(isinstance(x,int) and 0<=x<7 for x in v) for v in seed)
    assert all(any((a-b)%7 not in (0,1,6) for a,b in zip(x,y)) for x,y in combinations(seed,2))
    rows=set()
    for j in range(5):
        marg=Counter(v[j] for v in seed)
        for sign in (1,-1):
            for shift in range(7):
                rows.add(tuple(marg[(sign*x+shift)%7] for x in range(7)))
    assert all(sum(row)==367 and min(row)>0 for row in rows)
    return [tuple(rect.log_bounds(F(a,7**4)) for a in row) for row in sorted(rows)]


@lru_cache(maxsize=None)
def price(row):
    # A translation of a three-letter independent palette in a single site.
    den=lcm(*(v.denominator for v in row))
    counts=[int(den*v) for v in row]
    weights=[1]*7
    for _ in range(512):
        covered=[weights[i]+weights[i-2]+weights[i-4] for i in range(7)]
        weights=[max(1,sum(2**24*weights[i]*counts[j]//(den*covered[j])
                           for j in (i,(i+2)%7,(i+4)%7))) for i in range(7)]
    labels=[rect.log_bounds(F(weights[i]+weights[i-2]+weights[i-4],sum(weights))) for i in range(7)]
    one_site=shared.linear(*zip(row,labels))
    lower=[one_site,roots.SEED_LOG]
    # Four uniformly translated coordinates of the five-site code leave one
    # coordinate with a known conditional inclusion rate. Five residue classes
    # with identical raw type recover the per-site factor 1/5.
    for sliced in seed_slices():
        lower.append(shared.linear(*[(x/5,b) for x,b in zip(row,sliced)]))
    return max(v[0] for v in lower),max(v[1] for v in lower)


def canonical_price(row,order):
    perm=tuple(row[i] for i in order)
    return price(min(perm[i:]+perm[:i] for i in range(7)))


def variant(cut,free_weak):
    # On free weak sites retain the uniform type separately. On fixed weak
    # sites give each native group its usual multiplicity.
    weak=[(p*(1-free_weak),r) for p,r in roots.pilots("weak")]
    if free_weak:
        weak.append((free_weak,UNIFORM))
    strong=[(cut,(F(0),)*6+(F(1),)),(1-cut,(SIX/(1-cut),)*6+((SIX-cut)/(1-cut),))]
    rows={}
    for phase,pilot in (("weak",weak),("strong",strong)):
        matrix=pair_channel(phase)
        assert all(sum(p*x[i] for p,x in pilot)==SIX for i in range(7))
        rows[phase]=[(p,x,tuple(sum(x[i]*matrix[i][j] for i in range(7)) for j in range(7)))
                     for p,x in pilot]
    root_ord,candidate_ord=[],[]
    for tail in permutations(range(1,7)):
        if tail[0]>tail[-1]:
            continue
        order=(0,)+tail
        a,c=[],[]
        for ph,freq in (("weak",W),("strong",S)):
            for p,r,q in rows[ph]:
                ar=plus(roots.entropy(r),canonical_price(r,order))
                a.append((p*freq,roots.max_interval(shared.ZERO,ar)))
                c.append((p*freq,canonical_price(q,order)))
        root_ord.append(shared.linear(*a))
        candidate_ord.append(plus(LOG7,shared.linear(*c)))
    root_o=roots.minimum(root_ord)
    cand_o=roots.minimum(candidate_ord)
    assert len(root_ord)==360 and cand_o[0]>B[1]

    weak_charts=[(a,) for a in combinations(range(7),4)]
    strong_charts=[(a,b,w,tuple(sorted(set(range(7))-set(marked)-{sg})),sg)
                   for marked in combinations(range(7),3) for w in marked
                   for a,b in [tuple(x for x in marked if x!=w)] for sg in range(7) if sg not in marked]
    def score(ph,chart):
        return shared.linear(*[(p,roots.chart_value(r,chart)) for p,r,_ in rows[ph]])
    native_weak=score("weak",((0,2,4,6),))
    native_strong=score("strong",(0,2,4,(1,3,5),6))
    # In the weak phase the free-site loss is invariant under label choices,
    # and all fixed sites have nonnegative chart exponent. All strong charts
    # with singleton 6 have identical inputs up to permutation of the other
    # six letters. Compare every other strong chart strictly.
    for chart in weak_charts:
        if set(chart[0])!={0,2,4,6}:
            assert score("weak",chart)[0]>native_weak[1]
    for chart in strong_charts:
        if chart[-1]!=6:
            assert score("strong",chart)[0]>native_strong[1]
    upper=plus(times(W,native_weak),times(S,native_strong))
    other_weak=shared.linear((W,roots.minimum([score("weak",ch) for ch in strong_charts])),
                             (W,roots.minimum([score("strong",ch) for ch in weak_charts])),
                             (F(14,16),native_strong))
    assert root_o[0]>upper[1] and other_weak[0]>upper[1]
    assert len(weak_charts)==35 and len(strong_charts)==420

    weak_entropy=roots.entropy((F(4,7),SIX,SIX,SIX))
    disjoint=times(W*free_weak,weak_entropy)
    nearby=times(S*(1-cut),binary((A-cut)/(1-cut)))
    contained=times(S*(SIX-cut),binary((A-cut)/(SIX-cut)))
    original=times(S,strong_root(A))
    close(plus(upper,contained),plus(original,disjoint,nearby))
    return {"exact_root_rate":upper,"ordinary_candidate_times_seven":cand_o,
            "ordinary_root_certificate":root_o,"all_rich_refinements":plus(disjoint,nearby),
            "root_disjoint_rich_refinements":disjoint}


def replay():
    results=counts()
    results.pop("weak_schedule_entropy")
    bracket=lambda v:rect.bracket(*v,digits=7) if v!=shared.ZERO else ["1.0000000","1.0000000"]
    constructions={label:variant(cut,free) for label,cut,free in
                   [("release_weak_groups",A,F(1,14)),("release_strong_pins",COARSER,F(0))]}
    many=shared.linear((1,constructions["release_strong_pins"]["exact_root_rate"]),
                       (1,results["incompatible_schedules_per_such_candidate"]),
                       (-1,results["incompatible_schedules_per_candidate_packing_ceiling"]))
    assert many[0]>rect.log_bounds(F(229,100))[1]
    return {"schedule_overlap_rates":{n:bracket(v) for n,v in results.items()},
            "new_fixed_position_factor":"1/25",
            "actual_full_degree_candidates_with_many_pair_extension_lists":bracket(many),
            "genuine_code_constructions":{
                label:{n:bracket(v) for n,v in rates.items()} for label,rates in constructions.items()}}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True))
