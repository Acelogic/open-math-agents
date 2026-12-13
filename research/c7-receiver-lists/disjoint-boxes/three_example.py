"""Exact finite three-point calculation on 49 words, with no SDP solver.

Risks are treating a forbidden edge as a loop, using the wrong marginal
on repeated points, accepting an approximate PSD verdict, or assuming
an orbit reduction preserves transposition. Use rational elimination,
expand to all entries, and audit both full matrices and all reanchored
entries. This small example uses a rational seed and is independent of
the large-length Lean proof.
"""

from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json

VERTICES = list(product(range(7), repeat=2))
N = len(VERTICES)
POINTS = range(N)
SUB = [[7 * ((x - u) % 7) + (y - v) % 7 for u, v in VERTICES] for x, y in VERTICES]
ORB = [tuple(sorted(min(x, 7 - x) for x in a)) for a in VERTICES]
TYPES = sorted(set(ORB))
INDEX = range(len(TYPES))


def solve(matrix):
    for i in INDEX:
        pivot = next(j for j in range(i, len(matrix)) if matrix[j][i])
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        matrix[i] = [a / matrix[i][i] for a in matrix[i]]
        x = matrix[i]
        for j in INDEX:
            if i != j:
                t = matrix[j][i]
                matrix[j] = [a - t * b for a, b in zip(matrix[j], x, strict=True)]
    return [row[-1] for row in matrix]


def weights():
    # Rational choices a=4/5, b=9/25. The near letters have h=1.
    p = Q(83, 175)
    k = [p, p, p - Q(4, 5), p - Q(9, 25)]
    h = [k[x] * k[y] / (p * p) for x, y in ORB]
    g = [(1 - x) * N / (N - sum(h)) for x in h]
    assert sum(g) == N
    assert all((g[i] == 0 if max(ORB[i]) < 2 else g[i] > 0) for i in POINTS)
    rows = []
    for t, u in enumerate(TYPES):
        x = ORB.index(u)
        w = [g[y] * g[SUB[x][y]] / N for y in POINTS]
        a = [Q(0)] * len(TYPES)
        for y in POINTS:
            a[TYPES.index(ORB[y])] += 2 * w[y]
        a[t] += sum(w)
        rows.append(a + [1 - sum(w)])
    phi = solve(rows)
    v = [phi[TYPES.index(t)] for t in ORB]
    D = [
        [g[x] * g[y] * g[z] * (1 + v[x] + v[y] + v[z]) for y, z in enumerate(SUB[x])]
        for x in POINTS
    ]
    for x in POINTS:
        assert sum(D[x]) == N * g[x]
        for y in POINTS:
            z = SUB[x][y]
            assert D[x][y] == D[y][x] == D[SUB[0][x]][SUB[y][x]]
            assert D[x][y] >= 0
            assert bool(D[x][y]) == bool(g[x] * g[y] * g[z])
    return g, D, phi


def psd(A):
    m = [line[:] for line in A]
    assert all(m[i][j] == m[j][i] for i in POINTS for j in POINTS)
    pivots = []
    for i, row in enumerate(m):
        r = row[i]
        assert r >= 0, (i, float(r))
        if not r:
            assert not any(row[i:])
            continue
        pivots.append(r)
        for j in range(i + 1, N):
            c = m[j][i] / r
            if c:
                for k in range(i + 1, N):
                    m[j][k] -= c * row[k]
    return len(pivots)


def check(M, g, D):
    a = (M - 1) / N
    b = a * (M - 2) / N
    f = [a * g[x] + (x == 0) for x in POINTS]
    assert sum(f) == M
    A = [
        [f[y] if not x else f[x] if not y or x == y else b * D[x][y] for y in POINTS]
        for x in POINTS
    ]
    F = [[f[z] for z in sub] for sub in SUB]
    B = [[F[x][y] - A[x][y] for y in POINTS] for x in POINTS]
    for x in POINTS:
        assert A[x][x] == A[x][0] == A[0][x] == f[x]
        assert f[SUB[0][x]] == f[x]
        assert (f[x] == 0) == (x != 0 and max(ORB[x]) < 2)
        assert sum(A[x]) == M * f[x]
        for y in POINTS:
            assert A[x][y] == A[y][x] == A[SUB[0][x]][SUB[y][x]]
            assert max(0, f[x] + f[y] - 1) <= A[x][y] <= min(f[x], f[y], F[x][y])
    ranks = {n: psd(X) for n, X in [("pair", F), ("present", A), ("absent", B)]}
    data = "\n".join(" ".join(map(str, row)) for row in [f] + A)
    return dict(
        size=str(M), rank=ranks, table_sha256=sha256(data.encode("ascii")).hexdigest()
    )


def constants():
    # Rational comparisons supporting the estimates in THREE-INTEGERS.
    eps = Q(81, 100)
    checks = []
    for q, eta in [(Q(1001, 1000), Q(997, 1000)), (Q(103, 100), Q(915, 1000))]:
        assert q**3 * eta < 1
        assert max(q**6 * eps, q**2 * eta, eta) < Q(999, 1000)
        assert eps < eta**2
        checks.append(
            dict(q=str(q), eta=str(eta), q3eta=str(q**3 * eta), q6eps=str(q**6 * eps))
        )
    assert Q(999, 1000) ** 1000 < Q(3, 8)
    assert Q(3, 8) ** 200 < Q(1, 10**80)
    assert Q(51, 100) * Q(9, 5) + Q(1, 100) < 1
    return checks


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    g, D, phi = weights()
    res = check(Q(8), g, D)
    assert res["rank"] == {"pair": 49, "present": 40, "absent": 48}
    out = dict(
        n=2,
        N=N,
        types=TYPES,
        phi=list(map(str, phi)),
        example=res,
        constants=constants(),
    )
    print(json.dumps(out, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
