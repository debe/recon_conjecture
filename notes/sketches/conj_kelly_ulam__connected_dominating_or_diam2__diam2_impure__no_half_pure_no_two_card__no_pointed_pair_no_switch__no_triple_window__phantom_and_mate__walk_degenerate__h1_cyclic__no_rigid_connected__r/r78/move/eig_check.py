#!/usr/bin/env python3
"""Round 78, line MOVE, lead (b): numerical check of the residue form on ONE explicit pair.
G = CE12 (graph6 KqIUVHqMSxHq), t = 0, K = the unique profile-matching re-attachment of t with
nu != N(t) (found by wholemap.py; K is isomorphic to G but K != G).
For every simple non-main eigenvalue lam of G with unit eigenvectors v (G), v2 (K), v2_t = v_t != 0:
  (i)   |v2_a| = |v_b| whenever a (in K) and b (in G) have the same closed-walk and walk numbers
        (diagonal tie along a profile bijection: Godsil-McKay 1981 Thm 3.2 / Cor 3.3)
  (ii)  v2_a - v_a = v_t (N^K_a - N^G_a)/N_t at X = 1/lam, a != t   (residue of (W1); K-form:
        the sign is fixed by v2_t = v_t, there is no free sign per w)
  (iii) how many a have v2_a = -v_a != 0 (the vector does change by more than a global sign).
Floating point; tolerance 1e-7.  Not evidence for or against the conjecture."""
import itertools, numpy as np, networkx as nx
G = nx.from_graph6_bytes(b'KqIUVHqMSxHq'); n = G.number_of_nodes(); t = 0
A = nx.to_numpy_array(G)
def prof(M):
    P = np.eye(n); out = []
    for _ in range(n + 1):
        out.append(np.concatenate([np.diag(P), P.sum(1)])); P = P @ M
    return np.round(np.array(out).T).astype(np.int64)   # row v: (closed, walks) numbers
PG = prof(A); others = [v for v in range(n) if v != t]; N = [v for v in others if A[t, v]]
found = None
for nu in itertools.combinations(others, len(N)):
    if list(nu) == N: continue
    K = A.copy(); K[t, :] = 0; K[:, t] = 0; K[t, list(nu)] = 1; K[list(nu), t] = 1
    PK = prof(K)
    if (PK[t] == PG[t]).all() and sorted(map(tuple, PK[others])) == sorted(map(tuple, PG[others])):
        found = K; break
K = found; print("nu =", [v for v in others if K[t, v]], " N =", N)
lam, V = np.linalg.eigh(A); lam2, V2 = np.linalg.eigh(K)
print("cospectral:", np.allclose(lam, lam2, atol=1e-8))
one = np.ones(n); cnt = 0
for i in range(n):
    simple = all(abs(lam[i] - lam[j]) > 1e-6 for j in range(n) if j != i)
    v = V[:, i]; v2 = V2[:, i]
    if not simple or abs(v @ one) > 1e-7 or abs(v[t]) < 1e-7 or abs(lam[i]) < 1e-7: continue
    if v2[t] * v[t] < 0: v2 = -v2
    X = 1 / lam[i]
    # N(X) = (I - X A)^{-1} 1 has no pole at a non-main eigenvalue: use the pseudo-inverse
    NG = np.linalg.pinv(np.eye(n) - X * A, rcond=1e-9) @ one
    NK = np.linalg.pinv(np.eye(n) - X * K, rcond=1e-9) @ one
    i1 = all(abs(abs(v2[a]) - abs(v[b])) < 1e-7 for a in range(n) for b in range(n)
             if (PK[a] == PG[b]).all())
    i2 = np.allclose((v2 - v)[others], v[t] * (NK - NG)[others] / NG[t], atol=1e-6)
    flips = sum(1 for a in range(n) if abs(v2[a] + v[a]) < 1e-7 and abs(v[a]) > 1e-7)
    moved = sum(1 for a in range(n) if abs(v2[a] - v[a]) > 1e-7)
    cnt += 1
    print(f"lam={lam[i]:+.6f} (i) profile-equal => |v2|=|v|: {i1}  (ii) residue of W1: {i2}  (iii) entries changed: {moved}, of which exact sign flips: {flips}")
print("simple non-main eigenvalues with v_t != 0 checked:", cnt)
