# r92 mwk, item 3: vacuity test of "t-variation adds rank" on ONE tau-symmetric instance per size.
# Rank mod a prime of the vectors (g_{j1}(t0)^e1 g_{j2}(t0)^e2 g_{j3}(t0)^e3)_{(j1,j2,j3) in I^3},
# e_m >= 1, e1+e2+e3 <= n-1, for one t0 and for several t0. Not evidence for a theorem.
import random, sys
import numpy as np
P = 2147483629
def inv(a): return pow(int(a), P - 2, P)
def solve_mod(M, b):
    n = len(M); M = [[v % P for v in r] + [c % P] for r, c in zip(M, b)]
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i]); M[i], M[p] = M[p], M[i]
        iv = inv(M[i][i]); M[i] = [v * iv % P for v in M[i]]
        for r in range(n):
            if r != i and M[r][i]:
                f = M[r][i]; M[r] = [(a - f * c) % P for a, c in zip(M[r], M[i])]
    return [r[-1] for r in M]
def rank_mod(rows):
    A = np.array(rows, dtype=np.int64) % P; rk = 0; m, n = A.shape
    for c in range(n):
        nz = np.nonzero(A[rk:, c])[0]
        if len(nz) == 0: continue
        p = rk + nz[0]; A[[rk, p]] = A[[p, rk]]
        A[rk] = A[rk] * inv(A[rk, c]) % P
        f = A[:, c].copy(); f[rk] = 0
        nzr = np.nonzero(f)[0]
        A[nzr] = (A[nzr] - (f[nzr, None] * A[rk][None, :]) % P) % P
        rk += 1
        if rk == m: break
    return rk
def instance(p, f, seed):
    random.seed(seed); n = 2 * p + f; A = [[0] * n for _ in range(n)]
    def tau(v): return v ^ 1 if v < 2 * p else v
    for i in range(n):
        for j in range(i):
            if A[i][j] == 0 and random.random() < 0.5:
                for a, b in ((i, j), (tau(i), tau(j))): A[a][b] = A[b][a] = 1
    return A
def run(p, f, seed, nt):
    A = instance(p, f, seed); n = 2 * p + f
    es = [(a, b, c) for a in range(1, n) for b in range(1, n) for c in range(1, n) if a + b + c <= n - 1]
    rows = []; res = []
    for k in range(nt):
        t0 = n + 3 + 5 * k
        x = solve_mod([[(t0 if i == j else 0) - A[i][j] for j in range(n)] for i in range(n)], [1] * n)
        g = [x[2 * j] for j in range(p)]
        assert len(set(g)) == p
        pw = [[pow(v, e, P) for v in g] for e in range(n)]
        for (a, b, c) in es:
            rows.append([pw[a][i] * pw[b][j] % P * pw[c][k2] % P for i in range(p) for j in range(p) for k2 in range(p)])
        res.append(rank_mod(rows))
    print(f'p={p} f={f} n={n} target dim p^3={p**3} ranks after 1..{nt} parameters: {res}', flush=True)
run(7, 0, 1, 4)
run(6, 2, 2, 3)
run(9, 0, 3, 4)

# general length L: rank growth with the number of parameters (same vacuity test, ordered L-tuples)
from itertools import product as iprod
def runL(p, f, L, seed, nt, step=1):
    A = instance(p, f, seed); n = 2 * p + f
    es = [e for e in iprod(range(1, n), repeat=L) if sum(e) <= n - 1]
    idx = list(iprod(range(p), repeat=L)); rows = []; res = []
    for k in range(nt):
        t0 = n + 3 + 5 * k
        x = solve_mod([[(t0 if i == j else 0) - A[i][j] for j in range(n)] for i in range(n)], [1] * n)
        g = [x[2 * j] for j in range(p)]; assert len(set(g)) == p
        pw = np.array([[pow(v, e, P) for v in g] for e in range(n)], dtype=np.int64)
        for e in es:
            v = np.array([1], dtype=np.int64)
            for m in range(L): v = (v[:, None] * pw[e[m]][None, :] % P).reshape(-1)
            rows.append(v)
        if (k + 1) % step == 0 or k == nt - 1:
            res.append((k + 1, rank_mod(rows)))
            if res[-1][1] == p ** L: break
    print(f'L={L} p={p} f={f} n={n} exponent vectors per parameter={len(es)} target p^L={p**L} (parameters, rank): {res}', flush=True)
if len(sys.argv) > 1:
    runL(6, 0, 4, 4, 8)
    runL(5, 2, 4, 6, 4)
