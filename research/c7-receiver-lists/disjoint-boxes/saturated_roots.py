"""Verify simultaneous saturation of many rooted lists in one seven-cycle code."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
import json
from math import lcm
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import shared_fourth_words as shared
import symmetric_root_overlap as overlap
import whole_word_rectangles as rect


def entropy(row):
    return shared.linear(*[(p,rect.log_bounds(1/p)) for p in row if p])


def max_interval(a,b):
    return max(a[0],b[0]), max(a[1],b[1])


def pilots(phase):
    if phase=="weak":
        return [(F(len(g),7),tuple(F(int(x in g),len(g)) for x in range(7)))
                for g in rect.GROUPS["weak"]]
    return [(F(3,28),(F(0),)*6+(F(1),)),(F(25,28),(F(4,25),)*6+(F(1,25),))]


def profile_rows(phase):
    rows = pilots(phase)
    assert sum(p for p,_ in rows)==1
    assert all(sum(p*law[x] for p,law in rows)==F(1,7) for x in range(7))
    post = overlap.channels(phase)[0]
    pair = [[sum(a*b for a,b in zip(r,t)) for t in post] for r in post]
    result = []
    for p,root in rows:
        candidate = tuple(sum(root[x]*pair[x][z] for x in range(7)) for z in range(7))
        assert sum(root)==sum(candidate)==1
        result.append((p,root,candidate))
    return result


SEED_LOG = shared.linear((F(1,5),rect.log_bounds(367)),(-1,rect.log_bounds(7)))


@lru_cache(maxsize=None)
def palette(row):
    denominator = lcm(*(p.denominator for p in row))
    counts = [int(p*denominator) for p in row]
    weights = [1]*7
    scale = 2**24
    for _ in range(64):
        covered = [weights[i]+weights[i-2]+weights[i-4] for i in range(7)]
        weights = [max(1,sum(scale*weights[i]*counts[j]//(denominator*covered[j])
                             for j in (i,(i+2)%7,(i+4)%7))) for i in range(7)]
    total = sum(weights)
    hits = [F(weights[i]+weights[i-2]+weights[i-4],total) for i in range(7)]
    return max_interval(SEED_LOG,shared.linear(*[(p,rect.log_bounds(h)) for p,h in zip(row,hits) if p]))


def labeled_price(row,order):
    p = tuple(row[i] for i in order)
    return palette(min(p[i:]+p[:i] for i in range(7)))


def chart_value(row,chart):
    if len(chart)==1:
        block = chart[0]
        return entropy([sum(row[x] for x in block)]+[row[x] for x in range(7) if x not in block])
    a,b,w,other,single = chart
    specified = row[a]+row[b]
    coarse = [specified+row[w],sum(row[x] for x in other),row[single]]
    return shared.linear((1,entropy(coarse)),(1,shared.bit_mass(row[a],row[b])))


def minimum(values):
    return min(v[0] for v in values),min(v[1] for v in values)


def replay():
    seed = json.loads((HERE.parent/"phase-patterns"/"seed367.json").read_text())
    assert len(seed)==len(set(map(tuple,seed)))==367
    assert all(len(v)==5 and all(isinstance(x,int) and 0<=x<7 for x in v) for v in seed)
    assert all(any((a-b)%7 not in (0,1,6) for a,b in zip(x,y)) for x,y in combinations(seed,2))
    rows = {ph:profile_rows(ph) for ph in ("weak","strong")}
    ordinary = [[],[]]
    for tail in permutations(range(1,7)):
        if tail[0]>tail[-1]:
            continue
        order=(0,)+tail
        root, candidate = [],[]
        for phase,frequency in (("weak",F(1,16)),("strong",F(15,16))):
            for p,r,c in rows[phase]:
                local_root = shared.linear((1,entropy(r)),(1,labeled_price(r,order)))
                root.append((p*frequency,max_interval(shared.ZERO,local_root)))
                candidate.append((p*frequency,labeled_price(c,order)))
        ordinary[0].append(shared.linear(*root))
        ordinary[1].append(shared.linear((1,rect.log_bounds(7)),*candidate))
    assert len(ordinary[0])==360
    ordinary_root, candidate7 = map(minimum,ordinary)

    letters = set(range(7))
    weak = [(a,) for a in combinations(range(7),4)]
    strong = []
    for marked in combinations(range(7),3):
        for w in marked:
            a,b=sorted(set(marked)-{w})
            for sing in sorted(letters-set(marked)):
                other=tuple(sorted(letters-set(marked)-{sing}))
                strong.append((a,b,w,other,sing))
    assert len(weak)==35 and len(strong)==420
    def score(phase,chart):
        return shared.linear(*[(p,chart_value(r,chart)) for p,r,_ in rows[phase]])
    mins = {(phase,name):minimum([score(phase,chart) for chart in charts])
            for phase in rows for name,charts in (("weak",weak),("strong",strong))}
    native_weak_location = shared.linear((F(1,16),mins["weak","weak"]),(F(15,16),mins["strong","strong"]))
    other_weak_location = shared.linear((F(1,16),mins["weak","strong"]),(F(1,16),mins["strong","weak"]),
                                       (F(14,16),mins["strong","strong"]))
    aux = minimum([native_weak_location,other_weak_location])
    upper = shared.linear((F(15,16),score("strong",(0,2,4,(1,3,5),6))),
                          (F(1,16),score("weak",((0,2,4,6),))))
    free_strong = F(15,16)*F(25,28)
    closed = shared.linear((free_strong,entropy((F(12,25),F(12,25),F(1,25)))),
                           (free_strong*F(8,25),rect.log_bounds(2)))
    # The native value is a true upper. A strict rational certificate below it
    # suffices for the constructive statement, independent of equality of optima.
    lower = rect.log_bounds(F(24187138,10000000))[1]
    assert min(aux[0],ordinary_root[0])>lower
    assert other_weak_location[0]>upper[1] and ordinary_root[0]>upper[1]
    # All charts at the standard weak location attaining the minimum have
    # exactly the native symbolic entropy, as checked through the rational input
    # masses and marked-bit terms, including possible tied labelings.
    native = ((0,2,4,6),),(0,2,4,(1,3,5),6)
    def signature(phase,chart):
        terms={}
        def add(v,weight):
            if v and weight:
                terms[v]=terms.get(v,F(0))+weight
        for p,r,_ in rows[phase]:
            if len(chart)==1:
                cells = [sum(r[i] for i in chart[0])]+[r[i] for i in range(7) if i not in chart[0]]
            else:
                a,b,w,other,sing=chart
                ab=r[a]+r[b]
                cells=[ab+r[w],sum(r[x] for x in other),r[sing]]
                for bit in (r[a],r[b]):
                    if bit:
                        add(ab/bit,p*bit)
            for v in cells:
                if v:
                    add(1/v,p*v)
        return {k:v for k,v in terms.items() if k!=1}
    for phase,charts,ref in (("weak",weak,native[0]),("strong",strong,native[1])):
        nval=score(phase,ref)
        for chart in charts:
            value=score(phase,chart)
            if value[0]<=nval[1]:
                assert signature(phase,chart)==signature(phase,ref)
    assert max(upper[0],closed[0])<=min(upper[1],closed[1])
    logB = shared.linear((1,rect.log_bounds(7)),(F(22,112),rect.log_bounds(2)),
                         (-F(90,112),rect.log_bounds(3)))
    assert candidate7[0]>logB[1]
    # Taking the 448th power clears every exponent in the schedule count,
    # the native restricted-root rate and the balanced chart rate.
    root_power = F(25,12)**360 * 25**15 * 2**120
    schedule_power = (F(7,4)**16 * 7**12 * F(28,3)**45 * F(28,25)**375 /
                      (F(4,3)**45 * 4**15))
    assert root_power*schedule_power == F(7**448*2**88,3**360)
    return {"root_rate_exact":rect.bracket(*closed,digits=7),
            "schedule_count_divided_by_schedules_per_word_rate":rect.bracket(
                *shared.linear((1,logB),(-1,closed)),digits=7),
            "root_ordinary_rate_lower_certificate":rect.bracket(*ordinary_root,digits=7),
            "candidate_ordinary_density_times_seven_lower_certificate":rect.bracket(*candidate7,digits=7),
            "B":rect.bracket(*logB,digits=7),
            "ordinary_cycle_labelings":len(ordinary[0]),"weak_charts":len(weak),"strong_charts":len(strong),
            "strong_phase_fixed_six_fraction":"3/28","other_strong_sites_root_counts":[4,4,4,4,4,4,1]}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True))
