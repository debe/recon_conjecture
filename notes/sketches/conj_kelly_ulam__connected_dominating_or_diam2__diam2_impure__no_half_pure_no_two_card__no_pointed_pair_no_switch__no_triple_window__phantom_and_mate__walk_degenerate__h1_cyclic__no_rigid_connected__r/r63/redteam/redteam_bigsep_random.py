#!/usr/bin/env python3
"""How large is BigSepClass (J = []) among random tau-invariant graphs?  Script-level certificate
of membership, using s0 = t = t_T (spanBound_of_treeSpan), so no rooted-pattern enumeration:
  H1 G tau          : rank(walk vectors + degree-class indicators) = #tau-orbits  (vectors are
                      tau-invariant, so this is span = Sym, the annihilator form of H1)
  TreeSpan G tau t  : rank(rooted-tree hom vectors on <= t vertices) = #orbits, t least
  s0 + t <= n       : 2 t <= n
  rigid datum       : U = one random representative per pair + extra vertices, |U| = n - 2t,
                      some root x in U with every rooted induced embedding G[U] -> G keeping the
                      tau-orbit of every non-fixed vertex (VF2, Lean sense: fixed vertices free).
Also records MG cyclic and diam(G), diam(co-G) <= 2 (the leaf's metric clause).
Ranks mod a prime are lower bounds, #orbits is an upper bound, so rank = #orbits certifies.
Usage: redteam_bigsep_random.py <seed> <p> <f> <trials>"""
import sys, random, networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
P = 1_000_000_007
def rank(vecs, n):
    rows = [[x % P for x in v] for v in vecs]; r = 0
    for c in range(n):
        piv = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], P - 2, P); rows[r] = [x * inv % P for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]; rows[i] = [(a - f * b) % P for a, b in zip(rows[i], rows[r])]
        r += 1
    return r
def tree_cost(adj, n, orbits, tmax):
    by = {1: {tuple([1] * n)}}; allv = list(by[1])
    if rank(allv, n) == orbits: return 1
    for s in range(2, tmax + 1):
        new = set(tuple(sum(h[y] for y in adj[x]) for x in range(n)) for h in by[s - 1])
        for a in range(2, s):
            b = s - a + 1
            if 2 <= b <= a:
                for h1 in by[a]:
                    for h2 in by[b]: new.add(tuple(x * y for x, y in zip(h1, h2)))
        by[s] = new; allv += list(new)
        if rank(allv, n) == orbits: return s
    return None
seed, p, f, trials = map(int, sys.argv[1:5])
rng = random.Random(seed); n = 2 * p + f
tau = list(range(n))
for i in range(p): tau[2 * i], tau[2 * i + 1] = 2 * i + 1, 2 * i
stats = dict(h1=0, tree=0, rigid=0, mgcyc=0, d2=0, member=0, member_leafmetric=0)
for tr in range(trials):
    G = nx.Graph(); G.add_nodes_from(range(n))
    for i in range(p):
        if rng.random() < 0.5: G.add_edge(2 * i, 2 * i + 1)
        for j in range(i + 1, p):
            r = rng.random(); a, b = 2 * i, 2 * j
            if r < 0.3: G.add_edges_from([(a, b), (a, b + 1), (a + 1, b), (a + 1, b + 1)])
            elif r < 0.6: pass
            elif r < 0.8: G.add_edges_from([(a, b), (a + 1, b + 1)])
            else: G.add_edges_from([(a, b + 1), (a + 1, b)])
        for c in range(2 * p, n):
            if rng.random() < 0.5: G.add_edges_from([(2 * i, c), (2 * i + 1, c)])
    for c in range(2 * p, n):
        for d in range(c + 1, n):
            if rng.random() < 0.5: G.add_edge(c, d)
    adj = [set(G[x]) for x in range(n)]; deg = [len(a) for a in adj]
    orbits = p + f
    w = [[1] * n]
    for _ in range(n): w.append([sum(w[-1][y] for y in adj[x]) for x in range(n)])
    ind = [[1 if deg[x] == d else 0 for x in range(n)] for d in set(deg)]
    if rank(w + ind, n) < orbits: continue
    stats["h1"] += 1
    t = tree_cost(adj, n, orbits, n // 2)
    if t is None: continue
    stats["tree"] += 1
    MG = nx.Graph(); MG.add_nodes_from(range(0, 2 * p, 2))
    for i in range(p):
        for j in range(i + 1, p):
            if G.has_edge(2 * i, 2 * j) != G.has_edge(2 * i, 2 * j + 1): MG.add_edge(2 * i, 2 * j)
    cyc = not nx.is_forest(MG); stats["mgcyc"] += cyc
    d2 = nx.is_connected(G) and nx.is_connected(nx.complement(G)) and nx.diameter(G) <= 2 and nx.diameter(nx.complement(G)) <= 2
    stats["d2"] += d2
    k = n - 2 * t
    if k < p: continue
    ok = False
    for attempt in range(3):
        reps = [rng.choice((2 * i, 2 * i + 1)) for i in range(p)]
        rest = [v for v in range(n) if v not in reps]; rng.shuffle(rest)
        U = reps + rest[:k - p]
        for x in rng.sample(U, min(4, len(U))):
            Pg = G.subgraph(U).copy(); T = G.copy()
            for v in Pg: Pg.nodes[v]["r"] = (v == x)
            for v in T: T.nodes[v]["r"] = (v == x)
            gm = GraphMatcher(T, Pg, node_match=lambda a, b: a["r"] == b["r"])
            bad = False
            for m in gm.subgraph_isomorphisms_iter():
                if any(tau[u] != u and t_ not in (u, tau[u]) for t_, u in m.items()): bad = True; break
            if not bad: ok = True; break
        if ok: break
    stats["rigid"] += ok
    if ok:
        stats["member"] += 1
        stats["member_leafmetric"] += (cyc and d2)
print(f"n={n} p={p} f={f} trials={trials}:", stats)
