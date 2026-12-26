#!/usr/bin/env python3
"""Round 57 signedspec: script check, on the ONE witness W2, of the paper identity (handoff section 3)
for the degree-coloured walk counts of length 2 of the cards.

  N_C(d0,d1,d2) = number of walks u0 u1 u2 in the card C with deg_C(u_t) = d_t.
  For a hole v = u_i with no Q-edge at i and Q-girth 4 (no Q-odd triangle):
    N_{K-v}(d0,d1,d2) - N_{G-v}(d0,d1,d2)
      = - sum over k (k != i, k not M-adjacent to i, delta_i(k) = d1)
          sum over ordered (j, j'), both M-adjacent to i, with eps_kj * eps_kj' = -1,
            B_ij B_jk B_kj' B_j'i * theta_{d0}(j) * theta_{d2}(j'),
  theta_d(j) = [d = deg(u_j) - 1] - [d = deg(u_j)],  delta_i(k) = deg(u_k) - [u_i ~ u_k].
Equivalent matrix form of the vanishing (tested separately):
    (B^Q T_a B^Q D_c B^Q T_b B^Q)_ii = (B T_a B D_c B T_b B)_ii   for all a, b, c,
  T_a = diag[deg = a], D_c = diag[delta_i = c]  (on representatives).
The identity concerns the twist pair only; no hypomorphy is assumed."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from profile_lib import *

H = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]
NP = 8
medges = {(r, 4 + c): H[r][c] for r in range(4) for c in range(4)}
Qp = [(1, 5), (1, 6), (2, 5), (2, 6)]
Q = {frozenset(e) for e in Qp}
n, adj = build(NP, medges, 0, 3, 0.5, 0.5)
K = twist(adj, NP, Qp)
deg = [sum(r) for r in adj]
Bo = [[adj[2 * p][2 * q] - adj[2 * p][2 * q + 1] for q in range(NP)] for p in range(NP)]   # orbit-level B
eps = lambda p, q: -1 if frozenset((p, q)) in Q else 1
Mnb = lambda p: [q for q in range(NP) if q != p and Bo[p][q] != 0]

def N2(C):
    m = len(C); d = [sum(r) for r in C]; out = Counter()
    for u1 in range(m):
        nb = [w for w in range(m) if C[u1][w]]
        for u0 in nb:
            for u2 in nb: out[(d[u0], d[u1], d[u2])] += 1
    return out

ok = True
for i in range(NP):
    if any(i in e for e in Q): continue
    for v in (2 * i, 2 * i + 1):
        a, b = N2(card(K, v)), N2(card(adj, v))
        lhs = {w: a[w] - b[w] for w in set(a) | set(b) if a[w] != b[w]}
        rhs = Counter()
        for k in range(NP):
            if k == i or Bo[i][k] != 0: continue
            dk = deg[2 * k] - adj[2 * i][2 * k]
            for j in Mnb(i):
                for j2 in Mnb(i):
                    if Bo[j][k] == 0 or Bo[k][j2] == 0 or eps(k, j) * eps(k, j2) != -1: continue
                    w = Bo[i][j] * Bo[j][k] * Bo[k][j2] * Bo[j2][i]
                    for d0, t0 in ((deg[2 * j] - 1, 1), (deg[2 * j], -1)):
                        for d2, t2 in ((deg[2 * j2] - 1, 1), (deg[2 * j2], -1)):
                            rhs[(d0, dk, d2)] -= w * t0 * t2
        rhs = {w: x for w, x in rhs.items() if x}
        if lhs != rhs: ok = False; print("MISMATCH at hole", v)
        if v == 2 * i: print(f"hole pair {i}: number of degree words with a non-zero difference: {len(lhs)}")
    # matrix form
    bad = 0
    degs = sorted(set(deg[2 * p] for p in range(NP)))
    dl = [deg[2 * k] - adj[2 * i][2 * k] for k in range(NP)]
    for a_ in degs:
        for b_ in degs:
            for c_ in sorted(set(dl)):
                g = sum(Bo[i][j] * Bo[j][k] * Bo[k][j2] * Bo[j2][i] * (eps(i, j) * eps(j, k) * eps(k, j2) * eps(j2, i) - 1)
                        for j in range(NP) if deg[2 * j] == a_ for k in range(NP) if dl[k] == c_
                        for j2 in range(NP) if deg[2 * j2] == b_)
                bad += (g != 0)
    print(f"   matrix form at i = {i}: degree triples (a, b, c) where the coloured diagonal entry changes: {bad}")
print("identity holds at every tested hole:", ok)
print("orbit degrees:", [deg[2 * p] for p in range(NP)])
