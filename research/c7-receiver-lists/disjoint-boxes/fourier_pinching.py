"""Exact arithmetic for seven-cycle Fourier compression and the positive case."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import circulant_fitting as fitting

V = tuple(range(7))
SEED = Path(__file__).resolve().parent.parent / "phase-patterns" / "seed367.json"


def separates(x,y):
    return any((i-j)%7 not in (0,1,6) for i,j in zip(x,y,strict=True))


def replay_compression():
    # H_k = [[1,w^k],[w^-k,1]]. An index is a codeword and one
    # independent endpoint choice per position. Differences are
    # exponents in the seventh cyclotomic field.
    words = [tuple(w) for w in json.loads(SEED.read_text())]
    assert len(words)==len(set(words))==367 and all(len(w)==5 for w in words)
    assert all(all(x in V for x in w) for w in words)
    assert all(separates(x,y) for x,y in combinations(words,2))
    exact = {}
    for i,j,a,b in product(V,V,(0,1),(0,1)):
        exponents = Counter((i-j+a-b)*k%7 for k in V)
        # Reduce modulo 1+w+...+w^6. The result must be a scalar.
        reduced = [exponents[m]-exponents[6] for m in range(6)]
        assert reduced[1:]==[0]*5
        assert reduced[0]==(7 if (i+a-j-b)%7==0 else 0)
        exact[i,j,a,b]=reduced[0]
    outputs = {tuple((i+a)%7 for i,a in zip(w,mask,strict=True))
               for w in words for mask in product((0,1),repeat=5)}
    size=len(words)*2**5
    assert len(outputs)==size
    # Check every possible displacement of the expanded five-site code.
    # The five-site Fourier matrix has Gram 7^5 I on those columns.
    for step in product(V,repeat=5):
        value=prod(exact[i,0,0,0] for i in step)
        assert value==(7**5 if not any(step) else 0)
    return {"seed_words":len(words),"codeword_pairs":len(words)*(len(words)-1)//2,
            "one_site_cyclotomic_sums":len(exact),"distinct_endpoint_outputs":size,
            "five_site_displacements":7**5,"certified_gram_entries":size**2,
            "gram_diagonal":7**5,"gram_off_diagonal":0}


def product_moment():
    # Use a nonconstant table, including zero modes, at five lengths.
    cases=0
    schedule=(0,1,3,0,4,2,5)
    for n in range(1,6):
        mass=sum(prod(schedule[k] for k in word) for word in product(V,repeat=n))
        assert mass==sum(schedule)**n
        cases+=7**n
    return {"frequency_words":cases,"last_product_mass":mass}


def positive_blocks():
    # A rational cycle of vertex frames supported on incident edge spaces.
    # Each vertex mixes the two incident unit vectors by its own rotation.
    rotations=[(F(3,5),F(4,5)),(F(5,13),F(12,13)),(F(7,25),F(24,25)),
               (F(8,17),F(15,17)),(F(20,29),F(21,29)),(F(0),F(1)),(F(1),F(0))]
    frames=[]
    for i,(c,s) in enumerate(rotations):
        assert c*c+s*s==1
        for x,y in [(c,s),(-s,c)]:
            v=[F(0)]*7
            v[(i-1)%7],v[i]=x,y
            frames.append(v)
    def gram(rows):
        return [[sum(a*b for a,b in zip(x,y,strict=True)) for y in rows] for x in rows]
    def check(rows):
        k=gram(rows)
        assert all(k[i][j]==(i==j) for i,j in product(range(14),repeat=2)
                   if i//2==j//2 or (i//2-j//2)%7 not in (0,1,6))
        off_count=0
        for i in V:
            residual=[]
            for a in (2*i,2*i+1):
                row=[]
                for b in (2*i,2*i+1):
                    v=sum(k[a][u]*k[u][b] for u in range(14))
                    row.append(2*(a==b)-v)
                residual.append(row)
            (a,b),(c,d)=residual
            assert b==c and a>=0 and d>=0 and a*d>=b*b
            off_count+=a+d
        return off_count
    assert check(frames)==0
    # Add private orthogonal directions. The two columns at a vertex
    # have unequal private components, so local blocks genuinely mix.
    augmented=[]
    for i,v in enumerate(frames):
        a,b=rotations[i%7]
        augmented.append([a*x for x in v]+[b*int(j==i) for j in range(14)])
    slack=check(augmented)
    assert slack>0
    return {"matrix_size":14,"vertex_block_size":2,"neighbor_blocks_checked":14,
            "edge_frame_second_moment_slack":"0","augmented_second_moment_slack":str(slack)}


def bounds():
    theta=fitting.repair.shared.theta_bounds()
    half=fitting.sqrtv(fitting.times(F(1,7),theta))
    floor=fitting.sqrtv(fitting.point(F(1,2)))
    assert half[1] < floor[0]
    charge=fitting.mul(fitting.add(floor,fitting.times(-1,half)),
                       fitting.reciprocal(fitting.add(fitting.point(1),floor)))
    assert charge[0]>F('0.01093354')
    print_interval=lambda a: fitting.repair.fixed_point_bounds(a,10)
    # Two rank-one character vectors produce the degree-one positive
    # matrix. Two copies with unequal weights test its complete formula.
    checks=0
    for a,b in product(range(1,101),repeat=2):
        # At s=1/2 the squared root-sum bound is elementary.
        assert F(7*(a*a+b*b),(a+b)**2) >= F(7,2)
        checks+=1
    return {"lovasz_threshold":print_interval(theta),"necessary_moment_ratio_at_half":print_interval(half),
            "positive_floor_at_half":print_interval(floor),"positive_certificate_minimum":"7/2",
            "common_shift_necessary_fraction_at_half":print_interval(charge),
            "rank_one_weight_choices_checked":checks}


if __name__=="__main__":
    print(json.dumps({"compression":replay_compression(),"product_moment":product_moment(),
                      "positive_blocks":positive_blocks(),"thresholds":bounds()},indent=2))
