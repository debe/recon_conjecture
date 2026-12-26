#!/usr/bin/env python3
"""s' (SpanBound cost): least s such that the rooted counts of patterns on <= s vertices span the
tau-invariant vectors.  Computed from rooted CONNECTED INDUCED type counts (same span as rooted hom
counts of connected patterns on <= s vertices: the two families are related by triangular transforms
with nonzero diagonal; disconnected patterns add only scalar multiples).  Rank mod two primes.
Also: tree-tie of a NON-card-aligned twist (single MG edge) to show tree_tie is card-free.
Usage: span_cost.py <g6file> <smax> [taupairs as a-b,c-d,...]"""
import sys
from collections import Counter, defaultdict
sys.path.insert(0, "/home/db/repositories/recon_conjecture/tools/search")
import networkx as nx
from small_graphs import _leaves

G = nx.from_graph6_bytes(open(sys.argv[1]).read().strip().encode())
smax = int(sys.argv[2])
n = G.number_of_nodes()
tau = list(range(n))
if len(sys.argv) > 3:
    for pr in sys.argv[3].split(","):
        a, b = map(int, pr.split("-")); tau[a] = b; tau[b] = a
else:
    tau = [x ^ 1 if x < 16 else x for x in range(n)]
A = [set(G[x]) for x in range(n)]
assert all((tau[y] in A[tau[x]]) == (y in A[x]) for x in range(n) for y in range(n))
orb = sorted({min(x, tau[x]) for x in range(n)})
p = sum(1 for x in range(n) if x < tau[x])
deg = [len(A[x]) for x in range(n)]
print("n", n, "p", p, "orbits", len(orb), "diam", nx.diameter(G) if nx.is_connected(G) else None,
      "codiam", nx.diameter(nx.complement(G)) if nx.is_connected(nx.complement(G)) else None)

def rank_mod(rows, P):
    rows = [[v % P for v in r] for r in rows]
    rk = 0
    for c in range(len(rows[0]) if rows else 0):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], P - 2, P)
        rows[rk] = [(v * inv) % P for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                f = rows[i][c]; rows[i] = [(a - f * b) % P for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk

# H1 rank form
w = [[1] * n]
for _ in range(len(orb) + 2):
    w.append([sum(w[-1][y] for y in A[x]) for x in range(n)])
inds = [[1 if deg[x] == d else 0 for x in range(n)] for d in sorted(set(deg))]
print("H1 rank (walk+deg) mod p:", [rank_mod([[v[o] for o in orb] for v in w + inds], P) for P in (1000000007, 998244353)], "need", len(orb))

def rooted_canon(adj, S, x):
    S = list(S); idx = {v: i for i, v in enumerate(S)}
    la = [frozenset(idx[u] for u in adj[v] if u in idx) for v in S]
    edges = [(i, j) for i in range(len(S)) for j in la[i] if i < j]
    r = idx[x]
    cells = [[r], [i for i in range(len(S)) if i != r]] if len(S) > 1 else [[r]]
    best = None
    for order in _leaves(la, cells):
        pos = {v: i for i, v in enumerate(order)}
        b = tuple(sorted((min(pos[a], pos[c]), max(pos[a], pos[c])) for a, c in edges))
        if best is None or b < best: best = b
    return (len(S), best)

def connected_sets(adj, x, kmax):
    seen = {frozenset([x])}; frontier = [frozenset([x])]; out = []
    while frontier:
        nxt = []
        for S in frontier:
            out.append(S)
            if len(S) == kmax: continue
            nb = set()
            for v in S: nb |= adj[v]
            for v in nb - S:
                T = S | {v}
                if T not in seen: seen.add(T); nxt.append(T)
        frontier = nxt
    return out

cnt = {x: Counter(rooted_canon(A, S, x) for S in connected_sets(A, x, smax)) for x in orb}
types = sorted({t for x in orb for t in cnt[x]})
for s in range(1, smax + 1):
    ts = [t for t in types if t[0] <= s]
    rows = [[cnt[x][t] for x in orb] for t in ts]
    print(f"s = {s}: {len(ts)} rooted connected types, rank", [rank_mod(rows, P) for P in (1000000007, 998244353)], "of", len(orb))
