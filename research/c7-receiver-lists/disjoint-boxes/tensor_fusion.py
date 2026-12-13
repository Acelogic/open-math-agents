"""Exact end-to-end replay for scalar tensor tests.

Failure modes include admitting repeated labels from two different words,
mixing up the order of restrictions, assuming support already lies on
cliques, ignoring a sum over a hidden leg, missing cancellations in
positive characteristic, or treating a one-use test as repeatable.
"""
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Keep assertions enabled")

V = range(7)
triples = list(product(V, repeat=3))
pairs = list(combinations(range(3), 2))


def near(a, b):
    return (a-b) % 7 in (0, 1, 6)


def one_use(a):
    return len(set(a)) == 1 or any(a[i] != a[j] and near(a[i],a[j]) for i,j in pairs)


def group(a, b):
    return (a if a == b else (a+3) % 7) // 2


def tensor(a, b, c):
    return int(near(a,b) and group(a,b) == c//2)


def forced(cols, active):
    return [(i,j) for i,j in combinations(active,2) if all(near(t[i],t[j]) for t in cols)]


def merge(cols):
    active = [0,1,2]
    history = []
    while len(active) > 1:
        fixed = forced(cols,active)
        if not fixed:
            return history, False
        i,j = fixed[0]
        history.append(dict(pair=[i,j], accepted=len(cols)))
        cols = [t for t in cols if t[i] == t[j]]
        active.remove(j)
    assert set(cols) == {(a,a,a) for a in V}
    return history, True


def rank_mod(rows, q):
    a = [row.copy() for row in rows]
    r = 0
    for j in V:
        s = next((i for i in range(r,7) if a[i][j] % q), None)
        if s is None:
            continue
        a[r], a[s] = a[s], a[r]
        inv = pow(a[r][j],-1,q)
        for i in range(r+1,7):
            factor = inv*a[i][j] % q
            if factor:
                for k in range(j,7):
                    a[i][k] = (a[i][k] - factor*a[r][k]) % q
        r += 1
    return r



def balanced_witness():
    # A common suffix cannot repair unequal counts between distinct rows.
    # Verify all counts per row, all far pairs, every accepted column and
    # the exact factorial length after regrouping into m-symbol blocks.
    from hashlib import sha256
    from math import factorial

    m = 1008
    b = factorial(8)
    assert m >= 1000 and 9*m <= b and 7*b % m == 0
    assert (m+1)**7 * 20**m < 21**m
    block = [tuple((a+shift) % 7 for a in column)
             for shift in V for column in [(0,1,3),(0,2,1)]] * (m//14)
    pad = [(a,a,a) for a in V] * (m//7)
    assert len(block) == len(pad) == m
    columns = block*9 + pad*(7*b//m-9)
    assert len(columns) == 7*b and all(one_use(t) for t in columns)
    rows = [bytes(t[i] for t in columns) for i in range(3)]
    for row in rows:
        assert Counter(row) == {a:b for a in V}
    far_counts = [sum(not near(t[i],t[j]) for t in columns) for i,j in pairs]
    assert min(far_counts) > 0
    return dict(j=8, length=len(columns), copies_per_symbol=b, block=m, distinct_rows=3,
                witness_blocks=9, common_blocks=7*b//m-9, far_counts=far_counts,
                sha256_of_concatenated_rows=sha256(b"".join(rows)).hexdigest())


def replay():
    table = {t:tensor(*t) for t in triples}
    assert all(table[a,a,a] == 1 for a in V)
    assert all(v == sum(int(near(a,b) and group(a,b)==l)*int(c//2==l)
                        for l in range(4)) for (a,b,c),v in table.items())
    support = [t for t,v in table.items() if v]
    assert all(one_use(t) for t in support)
    assert forced(support,range(3)) == [(0,1)]
    nonclique = [t for t in support if any(not near(t[i],t[j]) for i,j in pairs)]
    assert nonclique
    history, ok = merge(support)
    assert ok and len(history) == 2
    weak = [t for t in triples if one_use(t)]
    assert not merge(weak)[1]
    cols = [(0,1,3),(0,2,1)]
    assert all(t in weak for t in cols)
    assert all(any(not near(t[i],t[j]) for t in cols) for i,j in pairs)
    # Each coefficient of the matrix after a third-leg contraction is
    # either zero or one of four class sums. The four sums are uniform.
    q = 5
    classes = Counter(tuple(sum(z[c] for c in V if c//2 == l) % q for l in range(4))
                      for z in product(range(q),repeat=7))
    assert len(classes) == q**4 and set(classes.values()) == {q**3}
    hist = Counter()
    for sums,count in classes.items():
        z = tuple(sums[c//2] if c % 2 == 0 else 0 for c in V)
        mat = [[sum(table[a,b,c]*z[c] for c in V) % q for b in V] for a in V]
        assert all(mat[a][b] == (sums[group(a,b)] if near(a,b) else 0) for a,b in product(V, repeat=2))
        r = rank_mod(mat,q)
        active = sum(mat[a][a] != 0 for a in V)
        assert 2*r >= active
        hist[r] += count
    assert sum(hist.values()) == q**7
    bias = sum(Q(count,q**(7+r)) for r,count in hist.items())
    assert Q(1,q**4) <= bias <= Q(2**7,q**4)
    # The exact count over this one small field already rules out 3 terms.
    assert bias < Q(1,q**3)
    return dict(balanced_counterexample=balanced_witness(), checked_entries=len(table), support=len(support), outside_cliques=len(nonclique),
                merges=history, one_use_counterexample=list(map(list,zip(*cols))),
                field=q, contractions=q**7, rank_histogram=hist, zero_probability=str(bias),
                forbidden_three_term_threshold=str(Q(1,q**3)), partition_rank=4)


if __name__ == "__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True))
