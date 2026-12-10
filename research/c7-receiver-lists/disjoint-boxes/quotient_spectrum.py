"""Replay the exact small-graph certificates for arbitrary fixed five-input summaries."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import hashlib
import json
from math import comb


CERT = Path(__file__).with_name("quotient-spectrum-certificates.json")


def pairs(n):
    return [(i,j) for j in range(n) for i in range(j)]


def graph(n, edges):
    rows = [0]*n
    for i,j in edges:
        rows[i] |= 1<<j
        rows[j] |= 1<<i
    return rows


def graph6(code):
    n = ord(code[0])-63
    bits = [((ord(c)-63)>>k)&1 for c in code[1:] for k in range(5,-1,-1)]
    return graph(n, [pair for pair,bit in zip(pairs(n),bits) if bit])


def key(g):
    return f"{len(g)}." + format(sum(1<<k for k,(i,j) in enumerate(pairs(len(g))) if (g[i]>>j)&1), "x")


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def is_clique(g, mask):
    return all((mask & ~(g[i] | (1<<i))) == 0 for i in vertices(mask))


def stable_sets(g, k):
    return [sum(1<<i for i in s) for s in combinations(range(len(g)), k)
            if all(not ((g[i]>>j)&1) for i,j in combinations(s,2))]


def five_bases():
    pp = pairs(5)
    indices = {edge:i for i,edge in enumerate(pp)}
    perms = [[indices[tuple(sorted((perm[i],perm[j])))] for i,j in pp] for perm in permutations(range(5))]
    seen = set()
    for mask in range(1<<len(pp)):
        if mask in seen:
            continue
        chosen = list(vertices(mask))
        seen.update(sum(1<<perm[i] for i in chosen) for perm in perms)
        g = graph(5, [pp[i] for i in chosen])
        if not stable_sets(g,4):
            yield g
    assert len(seen)==1024


def triangle_extensions(g):
    n = len(g)
    triples = stable_sets(g,3)
    hits = {m for m in range(1<<n) if all(m&t for t in triples)}
    minimal = sorted(m for m in hits if all((m ^ (1<<i)) not in hits for i in vertices(m)))
    for masks in combinations_with_replacement(minimal,3):
        rows = list(g) + [0]*3
        for i in range(3):
            rows[n+i] = masks[i] | ((7 ^ (1<<i))<<n)
            for j in vertices(masks[i]):
                rows[j] |= 1<<(n+i)
        yield rows


def maximal_cliques(g):
    n = len(g)
    # Bron–Kerbosch with a pivot, using bit masks for candidate vertices.
    masks = []
    def visit(in_set, possible, excluded):
        if not possible and not excluded:
            masks.append(in_set)
            return
        pivot = max(vertices(possible|excluded), key=lambda i:(possible&g[i]).bit_count())
        for i in vertices(possible & ~g[pivot]):
            bit = 1<<i
            visit(in_set|bit, possible&g[i], excluded&g[i])
            possible ^= bit
            excluded |= bit
    visit(0, (1<<n)-1, 0)
    return masks


def integer_cover(g, count):
    cs = maximal_cliques(g)
    @lru_cache(None)
    def fill(mask, budget):
        if not mask:
            return True
        if not budget:
            return False
        pivot = mask & -mask
        return any(fill(mask & ~c,budget-1) for c in cs if c & pivot)
    return fill((1<<len(g))-1, count)


def validate_cover(g, witness, ceiling):
    den, terms = witness
    assert den>0 and all(w>0 and 0<c<(1<<len(g)) and is_clique(g,c) for c,w in terms)
    assert all(sum(w for c,w in terms if (c>>i)&1)>=den for i in range(len(g)))
    assert 8*sum(w for _,w in terms) < ceiling*den


def positive_definite(matrix):
    # Bareiss elimination has the leading principal minors as pivots.
    a = [row[:] for row in matrix]
    assert all(a[i][j]==a[j][i] for i,j in pairs(len(a)))
    prev = 1
    for k in range(len(a)):
        pivot = a[k][k]
        assert pivot>0
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                v = a[i][j]*pivot-a[i][k]*a[k][j]
                a[i][j],rem = divmod(v,prev)
                assert rem==0
        prev = pivot


def symmetric(n, lower):
    assert len(lower)==n*(n+1)//2
    a = [[0]*n for _ in range(n)]
    it = iter(lower)
    for i in range(n):
        for j in range(i+1):
            a[i][j] = a[j][i] = next(it)
    return a


def check_response_example():
    corners = [(0,0,0),(1,0,0),(0,1,0),(1,1,0)]
    points = corners + [p for p in product(range(7),repeat=3) if p not in corners][:49]
    columns = {(1,*p,*(v*v%7 for v in p)) for p in points}
    assert len(columns)==53
    # The leading one turns linear dependence of three distinct columns
    # into a third column in the interior of their affine line.
    for a,b in combinations(columns,2):
        for t in range(2,7):
            assert tuple((x+t*(y-x))%7 for x,y in zip(a,b)) not in columns
    def encode(raw):
        cols=[(1,*p,*(v*v%7 for v in p)) for p in points]
        return tuple(sum(d*col[i] for d,col in zip(raw,cols))%7 for i in range(7))+(0,)*26
    zero = (0,)*53
    nearby = (1,6,6,1)+(0,)*49
    assert zero!=nearby and set(nearby)<={0,1,6} and encode(zero)==encode(nearby)
    return {"raw_sites":53,"check_sites":33,"all_five_sets_minimum_response_functions":343,
            "explicit_colliding_near_difference":[1,-1,-1,1]}


def verify():
    cert = json.loads(CERT.read_text())
    # McKay's published complete catalogues. The SHA-256s cover the
    # original graph6 files including their final newline.
    eight = cert["ramsey_34_8"]
    twelve = list(cert["ramsey_35_12"])
    assert cert["r34_8_sha256"]=="3068e421da9548f92c0c16196d8dc8f032eb83401716b01d96de8025a9614798"
    assert cert["r35_12_sha256"]=="322e7a54e67f4201bd37998ab420afb3eee41b1dcd6b277b7f055bda152da95e"
    assert len(eight)==len(set(eight))==3 and len(twelve)==len(set(twelve))==12
    for lines,sha in [(eight,cert["r34_8_sha256"]),(twelve,cert["r35_12_sha256"])]:
        assert hashlib.sha256(("\n".join(lines)+"\n").encode()).hexdigest()==sha
    for code in eight+twelve:
        g = graph6(code)
        assert not any(is_clique(g,sum(1<<i for i in s)) for s in combinations(range(len(g)),3))
        assert not stable_sets(g,4 if len(g)==8 else 5)
    used = set()
    totals = {}
    for n,bases,integer,ceiling in [(8,five_bases(),3,31),(11,map(graph6,eight),4,39)]:
        total=0
        fractional=0
        for g0 in bases:
            for g in triangle_extensions(g0):
                assert len(g)==n
                total+=1
                tag=key(g)
                if tag in cert["fractional_covers"]:
                    validate_cover(g,cert["fractional_covers"][tag],ceiling)
                    used.add(tag)
                    fractional+=1
                else:
                    assert integer_cover(g,integer),tag
        totals[str(n)]={"minimal_extensions":total,"fractional_cover_replays":fractional}
    assert used==set(cert["fractional_covers"])
    upper_count=0
    lower_values=[]
    for code,entry in cert["ramsey_35_12"].items():
        g=graph6(code)
        a=symmetric(12,entry["lower_triangle"])
        if entry["type"]=="primal":
            positive_definite(a)
            assert all(a[i][j]==0 for i,j in pairs(12) if (g[i]>>j)&1)
            value=Fraction(sum(map(sum,a)),sum(a[i][i] for i in range(12)))
            assert value>Fraction(48429,10000)
            lower_values.append(value)
        else:
            assert entry["type"]=="dual" and entry["denominator"]==5
            assert all(a[i][i]==5 for i in range(12))
            assert all(a[i][j]==5 for i,j in pairs(12) if not (g[i]>>j)&1)
            positive_definite([[(481 if i==j else 0)-20*a[i][j] for j in range(12)] for i in range(12)])
            upper_count+=1
    assert upper_count==1 and len(lower_values)==11
    h=Fraction(33176673,10**7)
    lo=Fraction(33176672,10**7)
    def cubic(x):
        return x**3+7*x**2-49*x+49
    assert cubic(lo)<0<cubic(h)
    s=Fraction(418429,10000)
    assert 37+Fraction(481,100)<(7/h)**5 and 37+Fraction(48429,10000)==s
    assert s*(lo/7)**5>1 and s**29*7**173>h**371
    assert 343*s**10>h**36
    g=Fraction(10035285,10**7)
    assert 1<g<343*s**10/h**36 and g**197>2
    assert g**212>7/lo and g**213>s*(h/7)**4
    assert 9*29+6*5 <= 6*53
    assert comb(49,5)==1906884 and comb(53,5)==2869685
    return {"triangle_extensions":totals, "ramsey_12_lower_certificates":len(lower_values),
            "lowest_certified_12_vertex_primal":str(min(lower_values)), "ramsey_12_upper_certificates":upper_count,
            "impossible_core_upper_bound":"481/100","lower_bound_for_every_fixed_49_label_quotient":"418429/10000",
            "systematic_53t_to_33t_necessary_budget":"6*q < 29*t",
            "ten_disjoint_five_input_maps_with_at_most_49_labels_each":"excluded at every positive scale",
            "context_dependent_ten_block_summaries":{
                "distinct_summary_tuples_K_selected_by_the_raw_tail":"K^197 > 2^t",
                "raw_letters_a_probed_only_in_the_tail":"212*a > t",
                "raw_letters_a_probed_anywhere_before_choosing_the_block_maps":"213*a > t"},
            "unrestricted_53_to_33_five_sets_requiring_at_least_50_response_functions":{
                "at_least":comb(49,5),"out_of":comb(53,5),"asymptotic_fraction_lower_limit":"(289/318)^5"},
            "map_passing_every_local_response_count_with_a_collision":check_response_example()}


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("The verification requires assertions.")
    print(json.dumps(verify(),indent=2))
