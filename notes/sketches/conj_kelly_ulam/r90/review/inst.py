"""(1) the r89 noh1 instances with G at walk corank two: WR / DWC1?  (2) small aligned pairs satisfying the hypotheses of iso_of_not_two_two"""
import sys, io, contextlib, random, itertools, networkx as nx
from cover import *
src = open('../../r89/noh1/nonvac.py').read().split("rng=random.Random(89)")[0]
ns = {}; exec(src, ns)
rng = random.Random(89)
for p, q, r in ((2,2,6),(3,3,8),(3,3,12),(4,3,10)):
    t = w = d = 0
    for _ in range(20):
        G, K = ns['build'](p, q, r, rng); V = list(G); ix = {v: i for i, v in enumerate(V)}
        A = [set(ix[u] for u in G[v]) for v in V]
        if corank(A, len(V)) != 2: continue
        t += 1; w += bool(wr(A, len(V))[0]); d += dwc1(A, len(V))
    print('noh1 family', p, q, r, 'corank2', t, 'WR', w, 'DWC1', d)
def iso(G, K, x): return nx.is_isomorphic(G.subgraph(set(G)-{x}), K.subgraph(set(G)-{x}))
from networkx.generators.atlas import graph_atlas_g
seen = {}
for G in graph_atlas_g():
    n = G.number_of_nodes()
    if n < 4 or n > 7: continue
    A = [set(G[v]) for v in range(n)]
    if corank(A, n) != 2: continue
    _, b = null(walks(A, n), n); vec = []
    for s in range(-3, 4):
        for t in range(-3, 4):
            v = [(s*x+t*y) % P for x, y in zip(*b)]; v = [x if x < P//2 else x-P for x in v]
            if any(v) and all(abs(x) <= 1 for x in v): vec.append(v)
    for a in vec:
        for c in vec:
            if any(x*y for x, y in zip(a, c)): continue
            D = {(u, v): a[u]*c[v]+c[u]*a[v] for u in range(n) for v in range(u)}
            if all((G.has_edge(u, v) == (z == -1)) for (u, v), z in D.items() if z):
                K = G.copy()
                for (u, v), z in D.items():
                    if z == 1: K.add_edge(u, v)
                    if z == -1: K.remove_edge(u, v)
                if all(iso(G, K, x) for x in range(n)):
                    k = (n, tuple(sorted((a.count(1), c.count(1))))); seen.setdefault(k, set()).add(nx.to_graph6_bytes(G, header=False).decode().strip())
for k, v in sorted(seen.items()): print('aligned pair K != G, corank 2, (n, sizes)', k, 'graphs', len(v), sorted(v)[:3])
