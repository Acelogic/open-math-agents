"""Rational certificates for the coarse overlap test at every symmetric arity."""

from fractions import Fraction as F
from itertools import combinations
import json
from math import factorial, isqrt, prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import shared_fourth_words as shared
import whole_word_rectangles as rect


def compositions(n,d):
    if d == 1:
        yield (n,)
    else:
        for j in range(n+1):
            for tail in compositions(n-j,d-1):
                yield (j,*tail)


def observations(k,rows):
    for c in compositions(k,len(rows[0])):
        copies = factorial(k)//prod(factorial(j) for j in c)
        observation = [copies*prod(p**j for p,j in zip(row,c)) for row in rows]
        if any(observation):
            yield observation


def channels(phase):
    chart,groups = rect.CHART[phase],rect.GROUPS[phase]
    output = [sum(F(1,7*len(row)) for row in chart if y in row) for y in range(4)]
    raw,coarse = [],[]
    for e in range(7):
        fine = [sum(F(1,2*len(chart[v])) for v in (e,(e+1)%7) if y in chart[v])
                for y in range(4)]
        raw.append([sum(fine[y]/(7*len(chart[x])*output[y]) for y in chart[x])
                    for x in range(7)])
        coarse.append(tuple(fine) if phase=="weak" else (fine[0]+fine[1],fine[2],fine[3]))
    group = [[sum(row[x] for x in g) for g in groups] for row in raw]
    posterior = [[raw[e][x] for e in range(7)] for x in range(7)]
    assert all(sum(row)==1 for matrix in (posterior,raw,group,coarse) for row in matrix)
    return posterior,group,coarse


def affinity_lower(rows):
    scale = 10**12
    def root(x):
        return F(isqrt(x.numerator*scale**2//x.denominator),scale)
    return [[sum(root(p*q) for p,q in zip(a,b)) for b in rows] for a in rows]


def balanced_type(kernel):
    # Rounding symmetric off-diagonal cells down and restoring each diagonal
    # gives the exact uniform margins. Only the resulting rational table is used
    # in the lower bound. Fixed-point scaling makes its selection reproducible.
    scale = 10**16
    weights = [[int(scale*v) for v in row] for row in kernel]
    for _ in range(80):
        for row in weights:
            total = 7*sum(row)
            row[:] = [scale*z//total for z in row]
        for y in range(7):
            total = 7*sum(row[y] for row in weights)
            for row in weights:
                row[y] = scale*row[y]//total
    den = 70000
    law = [[F(0) for y in range(7)] for x in range(7)]
    for x,y in combinations(range(7),2):
        p = F(den*(weights[x][y]+weights[y][x])//(2*scale),den)
        law[x][y] = law[y][x] = p
    for x,row in enumerate(law):
        row[x] = F(1,7)-sum(row)
    assert min(min(row) for row in law) >= 0
    assert all(sum(row)==F(1,7) for row in law)
    assert all(law[x][y]==law[y][x] and (kernel[x][y]>0 or not law[x][y])
               for x in range(7) for y in range(7))
    return law


def rate_certificate(phase,k):
    post,group,coarse = channels(phase)
    if k is None:
        profiles = sorted(set(coarse))
        rows = [[sum(q for q,t in zip(p,coarse) if t==profile) for profile in profiles]
                for p in post]
    else:
        obs = list(observations(k,coarse))
        rows = [[sum(v*x for v,x in zip(p,out)) for out in obs] for p in post]
    assert all(sum(row)==1 for row in rows)
    kernel = affinity_lower(rows)
    law = balanced_type(kernel)
    assert all(law[x][(x+1)%7] for x in range(7))
    if phase=="weak":
        assert all(law[x][y] for x,y in combinations((0,2,4,6),2))
    certificate = shared.linear(*[(mass,rect.log_bounds(kernel[x][y]/(49*mass)))
                                  for x,row in enumerate(law) for y,mass in enumerate(row) if mass])
    if k is None:
        return certificate,None
    information = (F(0),F(0))
    for out in observations(k,group):
        mass = sum(out)/7
        for row in post:
            joint = sum(p*q for p,q in zip(row,out))/7
            if joint:
                information = shared.linear((1,information),(joint,rect.log_bounds(7*joint/mass)))
    return certificate,information


def replay():
    log_seed_squared = shared.linear((F(2,5),rect.log_bounds(367)))
    log_B_squared = shared.linear((2,rect.log_bounds(7)),(F(44,112),rect.log_bounds(2)),
                                  (-F(180,112),rect.log_bounds(3)))
    checks = {}
    for k in (1,2,3,4,5,None):
        w,iw = rate_certificate("weak",k)
        t,it = rate_certificate("strong",k)
        actual = shared.linear((1,log_seed_squared),(F(1,16),w),(F(15,16),t))
        if k is None:
            cutoff = checks[5][1]
        else:
            cutoff = shared.linear((1,log_B_squared),(-F(1,16),iw),(-F(15,16),it))
        assert actual[0]>cutoff[1]
        checks[k] = actual,cutoff
    return {("all_arities_at_least_five" if k is None else str(k)):
                {"constructive_pair_weight_at_least":rect.bracket(*actual,digits=6)[0],
                 "high_rate_requirement_at_most":rect.bracket(*cutoff,digits=6)[1]}
            for k,(actual,cutoff) in checks.items()}


if __name__ == "__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True))
