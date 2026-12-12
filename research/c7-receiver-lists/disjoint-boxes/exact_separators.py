"""Replay the separator calculation end to end with rational enclosures.

Failures to catch include selecting a wrong cubic root, missing a vanishing
Fourier mode, rounding a tilt down, confusing ordered pairs and edges, losing
a mask bit, and counting an edge twice when both endpoints are peeled.
Run with python3 -I exact_separators.py. Assertions must remain enabled.
"""
import importlib.util
import json
from collections import Counter, deque
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, prod, ceil
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled")
here = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("receiver_moment", here/"receiver_moment.py")
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
Box = mod.Box

def dist(i):
    return min(i % 7, -i % 7)

def power(x, k):
    return prod([x]*k, start=Box(1))

def fourier(row, j, cosines):
    return row[0]+2*sum(row[i]*cosines[dist(i*j)] for i in (1,2,3))

c = Box('0.90096886790241','0.90096886790242')
beta = (2*c).reciprocal()
kappa = 1+2*beta
theta = 7*kappa.reciprocal()
R = [Box(1), beta, Q(1,2)*beta, Q(1,2)*(1+beta)]
degree = Q('1.419')
B = Q('3.316')
r = Q('0.9999618')
z = Q('0.999992')
D = Q('0.99413430')
n0 = 400000

def parameters():
    poly = lambda x: 8*x**3-4*x**2-4*x+1
    assert Q(3,4)<c.lo<c.hi<1 and poly(c.lo)<0<poly(c.hi)
    cosines = [Box(1), 2*c*c-1, 3*c-4*c*c*c, -c]
    lam = [1+2*beta*x for x in cosines]
    w = [x*kappa.reciprocal() for x in lam]
    # w_3 = 0 and w_1 = 2c-1 identically by substitution.
    assert (w[1]*w[1]-w[2]).lo > 0 and w[2].lo > 0
    g = -cosines[2]
    rho = c*c
    bhat1 = (g-c)*(1+g).reciprocal()
    bhat2 = (g+cosines[1])*(1+g).reciprocal()
    t2 = rho*w[2]*(bhat2*bhat2).reciprocal()
    ratio = t2*bhat1*bhat1*w[1].reciprocal()
    assert g.lo>0 and 0<t2.lo<t2.hi<1
    assert (ratio-g*g).lo>0 and (power(rho,3)-ratio).lo>0
    # By construction the B multiplier at frequency 3 is g + cos(4 pi/7)
    # divided by 1+g. The H/K ratios at frequencies 1,2 are g^2,c^2.
    J = [Box(Q(1,2)), None, Box('0.135806554845'), Box('0.387112195718')]
    J[1] = beta*(J[0]+2*cosines[1]*J[2]+2*cosines[2]*J[3])
    # This choice makes the frequency 3 coefficient exactly zero.
    assert all(0<a.lo and a.hi<=1 and (2*b.lo)**60>=a.hi**61 for a,b in zip(R,J))
    ratios = [fourier(J,j,cosines)*lam[j].reciprocal() for j in (0,1,2)]
    assert all(0<x.lo and x.hi<D for x in ratios)
    assert (theta.hi*r)**86 < 7**53 < theta.lo**86
    assert (1-rho.hi)/2 > Q(94,1000)
    assert (B/theta.lo)**94 < (z*r)**1000
    assert D**60*degree < (z*r)**61
    assert (3+c.hi)/4 < (z*r)**500
    # z^(-n0) by just the first four positive terms of the binomial.
    assert sum(comb(n0,j)*(1/z-1)**j for j in range(4))>10
    return dict(c=c.bounds(14), theta=theta.bounds(), tilt=[x.bounds() for x in J],
                tilt_ratios=[x.bounds() for x in ratios], t_squared=t2.bounds(),
                multiplier_ratio_1=ratio.bounds(), rho=rho.bounds(), n_min=n0,
                base_ratio_lower=str(r), decay=str(z), max_class_base=str(B),
                min_degree_base=str(degree), parity_rank_divisor=500)

def replay():
    seed = here.parent/'phase-patterns'/'seed367.json'
    words = [tuple(w) for w in json.loads(seed.read_text())]
    M, n = len(words), len(words[0])
    assert M == len(set(words)) == 367 and n==5
    assert all(len(x)==n and all(a in range(7) for a in x) for x in words)
    size = 1<<n
    # Three independent parities, nonlinear endpoint labels and a partition.
    def phi(s):
        return ((s & 7).bit_count()%2) + 2*((s & 26).bit_count()%2) + 4*((s & 13).bit_count()%2)
    assert set(map(phi,range(size)))==set(range(8))
    F = [int(x[0]*x[1]%7<3)+2*int(x[3]*x[4]%7<3)+4*int(x[1]*x[2]%7<3) for x in words]
    G = [int(x[2]*x[3]%7<3)+2*int(x[0]*x[4]%7<3)+4*int(x[1]*x[3]%7<3) for x in words]
    classes = [x[0] for x in words]
    at = range(M)
    cutoff = ceil(degree**n)
    graphs = [[set() for _ in at] for _ in range(size)]
    active = [set() for _ in range(size)]
    pairs = Counter()
    values = {}
    for i,x in enumerate(words):
        for j,y in enumerate(words):
            ds = [dist(a-b) for a,b in zip(x,y)]
            s = sum(1<<k for k,d in enumerate(ds) if d>=2)
            assert (i==j)==(s==0)
            active[s].add(i)
            same = classes[i]==classes[j]
            fwd = phi(s)==F[i]^G[j]
            rev = phi(s)==F[j]^G[i]
            if not (same or fwd or rev):
                graphs[s][i].add(j)
            key = tuple(sorted(ds))
            if key not in values:
                values[key] = prod([R[d] for d in key],start=Box(1))
            pairs[s,key,same,fwd,rev] += 1
    masses = [Box(0) for _ in range(size)]
    within = pred = reverse = Box(0)
    for (s,key,same,fwd,rev),count in pairs.items():
        weight = count*values[key]
        masses[s] += weight
        if same:
            within += weight
        if fwd:
            pred += weight
        if rev:
            reverse += weight
    assert sum(pairs.values())==M*M
    assert all(t.hi<=len(a) for t,a in zip(masses,active))
    total = sum(masses)
    assert total.lo*theta.lo**n >= size*M**2
    assert pred.lo==reverse.lo and pred.hi==reverse.hi
    assert pred.hi<=size*M*((3+c.lo)/4)**3
    assert (within.hi/(size*M))**1000 <= (Q(max(Counter(classes).values()))/theta.hi**n)**94
    kept, peeled, before = Box(0), Box(0), Box(0)
    cores = []
    def weight(i,j):
        return values[tuple(sorted(dist(a-b) for a,b in zip(words[i],words[j])))]
    for s,adj in enumerate(graphs):
        edges = sum(map(len,adj))
        before += sum(weight(i,j) for i in at for j in adj[i])
        alive = set(at)
        pending = deque(i for i in at if len(adj[i])<cutoff)
        lost = 0
        while pending:
            i = pending.popleft()
            alive.remove(i)
            assert len(adj[i])<cutoff
            lost += len(adj[i])
            for j in adj[i]:
                peeled += weight(i,j)
                adj[j].remove(i)
                if len(adj[j])==cutoff-1:
                    pending.append(j)
        assert lost<=M*degree**n
        assert all(len(adj[i])>=cutoff and adj[i]<=alive for i in alive)
        assert 2*lost+sum(len(adj[i]) for i in alive)==edges
        mass = sum((weight(i,j) for i in alive for j in adj[i]),start=Box(0))
        assert mass.hi<=len(alive)
        kept += mass
        cores.append(len(alive))
    assert (before.lo,before.hi)==(kept.lo+2*peeled.lo,kept.hi+2*peeled.hi)
    assert total.hi <= within.lo+pred.lo+reverse.lo+before.lo
    assert (peeled.hi/(size*M))**61 <= (degree*D**60)**n
    return dict(seed=seed.name, sha256=sha256(seed.read_bytes()).hexdigest(),
                ordered_pairs=M*M, masks=size, degree_cutoff=cutoff,
                nonempty_cores=sum(v>0 for v in cores), core_sizes=cores,
                active_counts=list(map(len,active)), weight_per_mask={
                    k:(Q(1,size)*v).bounds() for k,v in
                    [('all',total),('within',within),('prediction',pred),
                     ('before_peeling',before),('peeled_once',peeled),('kept',kept)]})

def product_and_walks():
    # Track ten-word example, rounding of the rank thresholds, the direction
    # of the two root paths, XOR cancellation, and correct choice of pivots.
    from itertools import product
    def mask(x,y):
        return sum(1<<i for i,(a,b) in enumerate(zip(x,y)) if dist(a-b)>=2)
    C = [(0,0),(6,5),(6,3),(5,1),(4,6),(4,4),(3,2),(2,6),(2,4),(1,2)]
    assert all((x==y)==(mask(x,y)==0) for x in C for y in C)
    minimum = [min(sum(mask(x,y)==s for y in C) for x in C) for s in range(4)]
    assert minimum==[1,3,3,2] and prod(minimum)>degree**8
    upper = Q('3.317667207395')
    assert 2<theta.lo<theta.hi<upper
    # Bound 2*(theta^86/7^53)^154/theta strictly below 1-4/16384.
    assert 2*upper**(86*154-1) < Q(4095,4096)*7**(53*154)
    # k >= (561/100)t is impossible for the annihilator on a binary cube.
    assert 2**561 * upper**(3300-561)<2**5300
    # A three-input, two-check graph obtained from the five-column syndrome.
    def enc(x):
        a,b,c = x
        return ((-a-b-3*c)%7,(-2*a-4*b-c)%7)
    W = list(product(range(7),repeat=3))
    def move(x,z):
        return tuple((a+b)%7 for a,b in zip(x,z))
    def path(x):
        def step(a,j):
            return min(j,a) if a<=3 else -min(j,7-a)%7
        return [tuple(step(a,j) for a in x) for j in range(4)]
    h = {}
    for x in W:
        p = path(x)
        assert p[0]==(0,0,0) and p[-1]==x
        h[x]=0
        for u,v in zip(p,p[1:]):
            assert mask(u,v)==0
            h[x] ^= mask(enc(u),enc(v))
    parities = [(s,i) for s in (1,2,3) for i in range(2) if (s>>i)&1]
    # Test every rank-one projection and every allowed singleton pivot.
    support = Counter()
    witnesses = Counter()
    for x in W:
        for z in product((-1,0,1),repeat=3):
            y = move(x,z)
            b = mask(enc(x),enc(y))
            assert (b==0)==(x==y)
            if x==y:
                continue
            val = h[x]^b^h[y]
            support[val]+=1
            for s,i in parities:
                if b==1<<i and (val&s).bit_count()%2:
                    witnesses[s,i]+=1
    assert 2*upper**4<7**3 and 4*upper**3<7**3
    assert set(witnesses)==set(parities)
    assert len(set(support)-{0})>=2
    assert sum(support.values())==343*26
    return dict(two_letter_minima=minimum, raw_messages=len(W),
                directed_near_edges=sum(support.values()),
                walk_sums=dict(sorted(support.items())),
                parity_pivot_witness_counts={f'{s}/{i}':witnesses[s,i] for s,i in parities},
                deletion_fraction='1/16384', codimension_divisor=154,
                cube_codimension_ratio_upper='561/100')


if __name__=='__main__':
    print(json.dumps(dict(parameters=parameters(), replay=replay(), walks=product_and_walks()),indent=2))
