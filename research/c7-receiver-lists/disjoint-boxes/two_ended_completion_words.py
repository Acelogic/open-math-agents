"""Exact checks for two-ended close neighbors among full-degree seven-cycle words."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import completion_library_menus as menus

s = menus.s
V = tuple(range(7))
A = tuple(tuple((t+i)%7 for i in range(6)) + (2*t%7,) for t in V)
B6 = tuple(tuple((t+i)%6 for i in range(6)) + ((2,2) if t<3 else (1,3)) for t in range(6))
USE_A, USE_B = F(13,50), F(2,5)
CHANGE_A, CHANGE_B = F(3,800), F(9,8000)
Z = F(7,6)
DEGREE = F("1.0195")
ZERO = s.shared.ZERO

def log_product(*terms):
    return s.shared.linear(*[(power,s.rect.log_bounds(value)) for power,value in terms])

def edge(i,j):
    return tuple(sorted((i,j)))

def charts():
    weak = [(g,) for g in combinations(V,4)]
    strong = [(*sorted(set(g)-{w}),w,tuple(sorted(set(V)-set(g)-{k})),k)
              for g in combinations(V,3) for w in g for k in sorted(set(V)-set(g))]
    return weak,strong

def verify_dictionaries():
    cycles = []
    for tail in permutations(V[1:]):
        if tail[0]<tail[-1]:
            order = (0,)+tail
            cycles.append(frozenset(edge(order[i-1],v) for i,v in enumerate(order)))
    weak,strong = charts()
    states = cycles+[frozenset(combinations(g,2)) for g, in weak]
    states += [frozenset([edge(a,w),edge(b,w),*combinations(other,2)]) for a,b,w,other,_ in strong]
    assert len(set(states))==len(states)==815
    for alphabet in (A,B6):
        for x,y in combinations(alphabet,2):
            differences = {edge(i,j) for i,j in zip(x,y) if i!=j}
            assert all(not differences <= g for g in states)
    for alphabet, shared in ((A,6),(B6,4)):
        for t,word in enumerate(alphabet):
            signs = []
            for side in (-1,1):
                other = alphabet[(t+side)%len(alphabet)]
                diff = [(y-x)%7 for x,y in zip(word,other)]
                assert sum(a not in (0,1,6) for a in diff)==1
                signs.append(diff)
            indices = [i for i in range(6) if signs[0][i] in (1,6) and signs[1][i] in (1,6)]
            assert len(indices)==shared and all(signs[0][i]+signs[1][i]==7 for i in indices)
            if alphabet == B6:
                assert all(sum(row[i] in (1,6) for i in range(6) if i not in indices)==1 for row in signs)
            for guess in product((1,6),repeat=shared):
                counts = [sum(a==row[i] for a,i in zip(guess,indices)) for row in signs]
                assert sum(Z**k for k in counts)<=1+Z**shared
    flag_moves = sum(sum((y-x)%7 in (1,6) for x,y in zip(B6[t][6:],B6[(t+h)%6][6:]))
                     for t in range(6) for h in (-1,1))
    assert F(flag_moves,12)==F(2,3)
    return cycles

def residual_cells():
    weak = [tuple(F(int(i in group),7) for i in V) for group in menus.halves.pairs.GROUPS["weak"]]
    cells,_ = menus.halves.phase_tables("strong")
    marked = tuple(sum(raw[i]*menus.SIGNAL.get(tuple(sorted(j)),0)
                       for j,(_,_,_,raw,_) in cells.items()) for i in V)
    bcounts = Counter(i for word in B6 for i in word)
    bp = tuple(F(bcounts[i],48) for i in V)
    assert bp==(F(1,8),F(3,16),F(1,4),F(3,16),F(1,8),F(1,8),0)
    result = {"weak":[weak,weak],"strong":[]}
    for mark in ((F(0),)*7,marked):
        free_mark = tuple(mark[i] if i!=6 else F(0) for i in V)
        pin_zero = s.COARSER-mark[6]
        free_zero = tuple(F(1,7)-mark[i]-pin_zero*(i==6)-USE_A/7-USE_B*bp[i] for i in V)
        assert min(free_zero)>0 and pin_zero>0
        rows = [free_zero,free_mark,tuple(s.COARSER*(i==6) for i in V)]
        assert all(sum(row[i] for row in rows)+USE_A/7+USE_B*bp[i]==F(1,7) for i in V)
        result["strong"].append(rows)
    return result

@lru_cache(maxsize=None)
def cell_group(row,group):
    mass=sum(row[i] for i in group)
    return s.times(mass,s.roots.entropy([row[i]/mass for i in group])) if mass else ZERO

def filler_rate(cycles,profiles):
    def average(phase,method):
        return s.shared.linear(*[(F(1,2),method(tuple(row))) for half in profiles[phase] for row in half if sum(row)])
    ordinary=[]
    for g in cycles:
        # Each rotated 3,3,1 coloring is proper. Fix its color pattern and vary within colors.
        order=[0]
        while len(order)<7:
            choices=sorted(x for x in V if x not in order and edge(order[-1],x) in g)
            order.append(choices[0])
        partitions=[]
        for i in V:
            groups=tuple(tuple(sorted(order[(i+j)%7] for j in group)) for group in ((0,2,4),(1,3,5),(6,)))
            assert all(not any(edge(a,b) in g for a,b in combinations(group,2)) for group in groups)
            partitions.append(groups)
        def score(row):
            choices=[s.plus(*(cell_group(row,group) for group in groups)) for groups in partitions]
            # Uniform translates of the checked five-site seed give a second lower bound.
            m=sum(row)
            choices.append(s.plus(cell_group(row,V),s.times(m,s.roots.SEED_LOG)))
            return max(a for a,b in choices),max(b for a,b in choices)
        ordinary.append(s.plus(s.times(s.W,average("weak",score)),s.times(s.S,average("strong",score))))
    stats={}
    for phase in ("weak","strong"):
        for tag,choices in zip(("weak","strong"),charts()):
            values=[]
            for chart in choices:
                def score(row):
                    m=sum(row)
                    return s.times(m,s.roots.chart_value(tuple(x/m for x in row),chart))
                values.append(average(phase,score))
            stats[phase,tag]=s.roots.minimum(values)
    aux_native=s.plus(s.times(s.W,stats["weak","weak"]),s.times(s.S,stats["strong","strong"]))
    aux_other=s.shared.linear((s.W,stats["weak","strong"]),(s.W,stats["strong","weak"]),(F(14,16),stats["strong","strong"]))
    return s.roots.minimum([*ordinary,aux_native,aux_other])

def replay():
    cycles=verify_dictionaries()
    filler=filler_rate(cycles,residual_cells())
    block_a,block_b=s.S*USE_A/7,s.S*USE_B/8
    root=s.plus(filler,log_product((block_a,7),(block_b,6)))
    hops=CHANGE_A+CHANGE_B
    adjacent=6*CHANGE_A+F(17,3)*CHANGE_B
    assert F(9,4000)<hops<F(1,200)<adjacent
    degree=s.shared.linear((block_a,s.binary(CHANGE_A/block_a)),(block_b,s.binary(CHANGE_B/block_b)),(hops,s.LOG2))
    sign=log_product((1,F("1.0004")),(-F(8,11)*adjacent+F(5,3)*CHANGE_B,Z),
                     (CHANGE_A,(1+Z**6)/2),(CHANGE_B,(1+Z**4)/2))
    assert degree[0]>s.rect.log_bounds(DEGREE)[1] and sign[1]<0
    by_phase=[(s.W,menus.site_rates("weak")),(s.S,menus.site_rates("strong"))]
    cost,gain=[s.shared.linear(*[(w/2,values[i]) for w,values in by_phase]) for i in (0,1)]
    use=s.shared.linear((1,cost),(-1,gain))
    counts=s.counts()
    root_degree=s.plus(counts["true_neighbors_of_a_root"],counts["extensions_of_a_root_candidate_pair"])
    # The sampled label's probability uses only the two observable groups.
    for phase in ("weak","strong"):
        cells,_=menus.halves.phase_tables(phase)
        rho=[sum(r[4][i] for r in cells.values()) for i in range(4)]
        for mass,_,_,raw,fine in cells.values():
            for x,box in enumerate(s.rect.CHART[phase]):
                assert sum(fine[i] for i in box)==7*raw[x]*sum(rho[i] for i in box)
    rates={"explicit_root_base_lower":root,"filler_base_lower":filler,
           "regular_neighbor_base":degree,"covered_fraction_base_upper":sign,
           "labels_per_high_rate_root":use,
           "four_word_completions_per_root":root_degree,
           "restricted_four_word_completions_per_root_label":s.shared.linear((1,root_degree),(-1,use)),
           "high_rate_neighbors_per_qualifying_label":s.shared.linear((1,s.rect.log_bounds(DEGREE)),(-1,gain))}
    s.seed_slices()
    candidate=s.variant(s.COARSER,F(0))["ordinary_candidate_times_seven"]
    assert candidate[0]>s.B[1]
    rates["candidate_density_times_seven_lower"]=candidate
    return {"states_checked":{"ordinary":len(cycles),"weak":35,"strong":420},
            "block_usage_in_each_strong_half":[str(USE_A),str(USE_B)],
            "changed_blocks_per_physical_site":[str(CHANGE_A),str(CHANGE_B)],
            "far_fraction":str(hops),"adjacent_fraction":str(adjacent),"sign_tilt":str(Z),
            "bases":{name:s.rect.bracket(*value,digits=8) for name,value in rates.items()}}

if __name__=="__main__":
    print(json.dumps(replay(),indent=2))
