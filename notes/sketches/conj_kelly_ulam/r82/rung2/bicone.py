#!/usr/bin/env python3
"""Explicit family for the coverage question at r = 1 (one extension): the 'double cone over a
bicirculant'.  Vertices v, v2, a_i, b_i (i in Z_m); v ~ all a_i, v2 ~ all b_i; a_i ~ a_{i+d} (d in DA);
b_i ~ b_{i+d} (d in DB); a_i ~ b_{i+d} (d in DX).  Regular iff |DA| + |DX| = |DB| + |DX| = m - 1 ... (checked).
For each regular member: coverage of G = S - v by K = S - a_0 and by K = S - b_0 (canonical cards,
profiles modulo two primes).  usage: bicone.py m"""
import sys, os, itertools
import numpy as np, networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '../../../../../tools/search'))
from small_graphs import canon
P1, P2 = 268435399, 268435367
def profiles(A):
    n = A.shape[0]; out = [[] for _ in range(n)]
    for P in (P1, P2):
        M = np.eye(n, dtype=np.int64)
        for _ in range(n + 1):
            d = np.diagonal(M); s = M.sum(axis=1) % P
            for v in range(n): out[v].append((int(d[v]), int(s[v])))
            M = (M @ A) % P
    return [tuple(p) for p in out]
def dele(A, S):
    idx = [i for i in range(A.shape[0]) if i not in S]; return A[np.ix_(idx, idx)], idx
def cover(A, v, b):
    G, ig = dele(A, [v]); K, ik = dele(A, [b])
    if canon(nx.from_numpy_array(G)) == canon(nx.from_numpy_array(K)): return None
    pg, pk = profiles(G), profiles(K)
    if sorted(pg) != sorted(pk): return 'untied'
    ck = {(canon(nx.from_numpy_array(dele(K, [s])[0])), pk[s]) for s in range(K.shape[0])}
    return sum(1 for t in range(G.shape[0]) if (canon(nx.from_numpy_array(dele(G, [t])[0])), pg[t]) in ck)
m = int(sys.argv[1])
syms = [d for d in range(1, m // 2 + 1)]
seen = set()
for ka in range(0, len(syms) + 1):
    for DA in itertools.combinations(syms, ka):
        for DB in itertools.combinations(syms, ka):
            for kx in range(1, m):
                for DX in itertools.combinations(range(m), kx):
                    n = 2 * m + 2; A = np.zeros((n, n), dtype=np.int64)
                    a = lambda i: 2 + i % m; b = lambda i: 2 + m + i % m
                    for i in range(m):
                        A[0, a(i)] = A[a(i), 0] = 1; A[1, b(i)] = A[b(i), 1] = 1
                        for d in DA: A[a(i), a(i + d)] = A[a(i + d), a(i)] = 1
                        for d in DB: A[b(i), b(i + d)] = A[b(i + d), b(i)] = 1
                        for d in DX: A[a(i), b(i + d)] = A[b(i + d), a(i)] = 1
                    deg = set(A.sum(axis=1).tolist())
                    if len(deg) != 1: continue
                    c = canon(nx.from_numpy_array(A))
                    if c in seen: continue
                    seen.add(c)
                    r1, r2 = cover(A, 0, a(0)), cover(A, 0, b(0))
                    print(f"m={m} DA={DA} DB={DB} DX={DX} k={deg.pop()} n={n-1}: coverage of S-v by S-a0: {r1}; by S-b0: {r2}")
print("regular members (up to isomorphism):", len(seen), " (None = isomorphic, i.e. v similar to that vertex)")
