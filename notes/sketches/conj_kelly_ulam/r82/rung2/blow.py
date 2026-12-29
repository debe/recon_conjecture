#!/usr/bin/env python3
"""Coverage for a pair of weighted selector blow-ups G = S_r(a), K = S_r(b) (first evaluator:
canonical forms with twin pruning, profiles modulo two primes for lengths 0..2n).
Prints per kind of vertex (port class i / pair vertex / selector vertex) how many are covered.
usage: blow.py a1,a2,.. b1,b2,.."""
import sys, os, collections
import numpy as np, networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '../../../../../tools/search'))
from small_graphs import canon
from graphs import named
P1, P2 = 268435399, 268435367
def profiles(A):
    n = A.shape[0]; out = [[] for _ in range(n)]
    for P in (P1, P2):
        M = np.eye(n, dtype=np.int64)
        for _ in range(2 * n + 1):
            d = np.diagonal(M); s = M.sum(axis=1) % P
            for v in range(n): out[v].append((int(d[v]), int(s[v])))
            M = (M @ A) % P
    return [tuple(p) for p in out]
def card(A, t):
    idx = [i for i in range(A.shape[0]) if i != t]
    return canon(nx.from_numpy_array(A[np.ix_(idx, idx)]))
a = [int(x) for x in sys.argv[1].split(',')]; b = [int(x) for x in sys.argv[2].split(',')]
G, K = named('sel:' + sys.argv[1]), named('sel:' + sys.argv[2])
AG, AK = nx.to_numpy_array(G, dtype=np.int64), nx.to_numpy_array(K, dtype=np.int64)
n = AG.shape[0]
iso = canon(G) == canon(K)
pg, pk = profiles(AG), profiles(AK)
ck = {(card(AK, s), pk[s]) for s in range(n)}
ck_noprof = {c for c, _ in ck}
kind = []
for i, w in enumerate(a): kind += [f"port class {i} (size {w})"] * w
kind += ["pair/selector vertex"] * (n - sum(a))
cov = collections.Counter(); covn = collections.Counter(); tot = collections.Counter()
for t in range(n):
    c = card(AG, t); tot[kind[t]] += 1
    if (c, pg[t]) in ck: cov[kind[t]] += 1
    if c in ck_noprof: covn[kind[t]] += 1
print(f"G=S({a}) K=S({b}) n={n} isomorphic={iso} degree sequences equal={sorted(AG.sum(axis=1).tolist()) == sorted(AK.sum(axis=1).tolist())} "
      f"profile multisets equal={sorted(pg) == sorted(pk)}")
for k in tot:
    print(f"  {k}: {tot[k]} vertices, card is a card of K: {covn[k]}, at a profile-equal vertex: {cov[k]}")
print(f"  coverage with profile ties: {sum(cov.values())} of {n}; without ties: {sum(covn.values())} of {n}")
