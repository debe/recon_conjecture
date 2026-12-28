#!/usr/bin/env python3
"""Round 78, line MOVE: evaluate the whole-map classes on ONE explicit graph (encoding test).

By the compiled `wholeMove_iff_apex`, a permutation pi fixing t has the whole-map system iff the
re-attachment K of t to nu = N(t) + (deg.pi - deg) has, at every v, the closed-walk and walk
numbers of G at pi(v).  So for each t we list the traces nu (|nu| = deg t) whose re-attachment has
the same profile at t and the same multiset of profiles off t ("match"):
  WholeMoveFree at t  <=>  the only match is nu = N(t)
  WholeMoveTame at t  <=>  every match is isomorphic to G   (= round 73's ApexHagosDet at t)
Also reports the WR test at t (brute force over the same traces: sign pattern is automatic,
card-degree balance, orthogonality to the card walk vectors).
Exact integers (Python ints); a modular prefilter only discards.
usage: wholemap.py P4 | A | g6 <graph6>      (A = C19^5 - v)"""
import sys, itertools
import networkx as nx
import numpy as np

P = 268435399  # prime < 2^28

def profiles_exact(A):
    n = len(A)
    M = [[int(i == j) for j in range(n)] for i in range(n)]
    prof = [[] for _ in range(n)]
    for _ in range(n + 1):
        for v in range(n):
            prof[v].append((M[v][v], sum(M[v])))
        M = [[sum(M[i][k] * A[k][j] for k in range(n) if M[i][k]) for j in range(n)] for i in range(n)]
    return [tuple(p) for p in prof]

def profiles_mod(A):
    n = A.shape[0]
    M = np.eye(n, dtype=np.int64)
    out = []
    for _ in range(n + 1):
        out.append(np.stack([np.diagonal(M), M.sum(axis=1) % P], axis=1))
        M = (M @ A) % P
    return np.stack(out, axis=1).reshape(n, -1)  # row v = profile of v

def main():
    if sys.argv[1] == 'P4':
        G = nx.path_graph(4)
    elif sys.argv[1] == 'A':
        G = nx.circulant_graph(19, [1, 2, 3, 4, 5]); G.remove_node(0)
        G = nx.convert_node_labels_to_integers(G)
    else:
        G = nx.from_graph6_bytes(sys.argv[2].encode())
    n = G.number_of_nodes()
    A = np.array([[int(G.has_edge(i, j)) for j in range(n)] for i in range(n)], dtype=np.int64)
    deg = A.sum(axis=1)
    PG = profiles_mod(A)
    PGx = profiles_exact(A.tolist())
    free, tame, wr = [], [], []
    for t in range(n):
        others = [v for v in range(n) if v != t]
        N = frozenset(v for v in others if A[t, v])
        B = A.copy(); B[t, :] = 0; B[:, t] = 0
        degB = B.sum(axis=1)
        tgt_deg = sorted(deg[v] for v in others)
        tgt_rows = sorted(map(tuple, PG[others].tolist()))
        tgt_exact = sorted(PGx[v] for v in others)
        # card walk vectors for the WR test
        W = [np.ones(n, dtype=object)]
        Bo = B.astype(object)
        for _ in range(n):
            W.append(Bo.dot(W[-1]))
        Wm = np.array(W, dtype=object)            # (n+1) x n
        match, iso, wrfail = 0, 0, 0
        for nu in itertools.combinations(others, len(N)):
            s = frozenset(nu)
            if s == N:
                continue
            d = degB.copy()
            d[list(nu)] += 1
            # WR test for delta = 1_nu - 1_N (delta != 0 here)
            delta = np.zeros(n, dtype=object)
            for v in nu: delta[v] += 1
            for v in N: delta[v] -= 1
            bal = all(sum(int(delta[v]) for v in others if degB[v] == j) == 0 for j in set(degB[others]))
            if bal and all(int(Wm[k].dot(delta)) == 0 for k in range(n + 1)):
                wrfail += 1
            if sorted(d[v] for v in others) != tgt_deg:
                continue
            K = B.copy()
            K[t, list(nu)] = 1; K[list(nu), t] = 1
            PK = profiles_mod(K)
            if tuple(PK[t]) != tuple(PG[t]) or sorted(map(tuple, PK[others].tolist())) != tgt_rows:
                continue
            PKx = profiles_exact(K.tolist())
            if PKx[t] != PGx[t] or sorted(PKx[v] for v in others) != tgt_exact:
                continue
            match += 1
            H = nx.from_numpy_array(K)
            if nx.is_isomorphic(G, H):
                iso += 1
        print(f"t={t} deg={deg[t]} WR-defects={wrfail} profile-matches(nu!=N)={match} of which iso={iso}")
        if wrfail == 0: wr.append(t)
        if match == 0: free.append(t)
        if match == iso: tame.append(t)
    print("n =", n)
    print("WR vertices:", wr)
    print("WholeMoveFree vertices:", free)
    print("WholeMoveTame (ApexHagosDet) vertices:", tame)

main()
