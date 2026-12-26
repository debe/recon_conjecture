#!/usr/bin/env python3
"""WF status of one explicit graph for the twist Q = E(MG): number of vertices v such that the
cards G - v and G^Q - v are NOT fractionally isomorphic (joint colour refinement on the disjoint
union; equal stable colour histograms <=> fractional isomorphism, Tinhofer -- UNVERIFIED citation).
0 would be the WF hypothesis (graph outside the checked WF class for this Q).
Usage: wf_status.py <g6 file> <npairs>"""
import sys, itertools
from collections import Counter
import networkx as nx
G = nx.from_graph6_bytes(open(sys.argv[1]).read().strip().encode()); n = G.number_of_nodes()
npair = int(sys.argv[2]); tau = list(range(n))
for i in range(npair): tau[2*i] = 2*i+1; tau[2*i+1] = 2*i
adj = [[False]*n for _ in range(n)]
for a, b in G.edges(): adj[a][b] = adj[b][a] = True
assert all(adj[tau[x]][tau[y]] == adj[x][y] for x in range(n) for y in range(n))
reps = [v for v in range(n) if v < tau[v]]; rep = [min(v, tau[v]) for v in range(n)]
medges = {(a, b) for a, b in itertools.permutations(reps, 2) if adj[a][b] != adj[a][tau[b]]}
K = [[(not adj[x][y]) if (rep[x], rep[y]) in medges else adj[x][y] for y in range(n)] for x in range(n)]
def refine(A1, A2):
    m = len(A1); N = 2*m
    nb = [[j for j in range(m) if A1[i][j]] for i in range(m)] + [[m + j for j in range(m) if A2[i][j]] for i in range(m)]
    col = [0]*N
    while True:
        sig = [(col[i], tuple(sorted(col[j] for j in nb[i]))) for i in range(N)]
        ids = {s: k for k, s in enumerate(sorted(set(sig)))}
        new = [ids[s] for s in sig]
        if len(set(new)) == len(set(col)): return new[:m], new[m:]
        col = new
bad = []
for v in range(n):
    keep = [x for x in range(n) if x != v]
    c1, c2 = refine([[adj[a][b] for b in keep] for a in keep], [[K[a][b] for b in keep] for a in keep])
    if Counter(c1) != Counter(c2): bad.append(v)
c1, c2 = refine(adj, K)
print(f"n={n} |E(MG)|={len(medges)//2}; G vs G^Q fractionally isomorphic: {Counter(c1)==Counter(c2)}; "
      f"cards not fractionally isomorphic: {len(bad)} of {n} (0 would be the WF hypothesis)")
