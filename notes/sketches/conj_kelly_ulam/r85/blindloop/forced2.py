#!/usr/bin/env python3
"""For the feasible systems: automorphism groups of random colourings; orbit of pair P2."""
import sys, random, itertools
import networkx as nx
from bl import System, walk_profile, parse_sys
rng = random.Random(85)
seen = set(); k = 0
for line in open(sys.argv[1]):
    if not line.startswith('SYS') or line in seen: continue
    seen.add(line)
    n, I, F, tau, holes = parse_sys(line)
    S = System(n, tau, Q=[(0, 2)])
    for u, f in holes: S.hole(u, f)
    for i in range(3): S.matching(2 * i, 2 * ((i + 1) % 3))
    if n == 8: continue
    best = None
    for t in range(40):
        E = S.colour(rng)
        G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(tuple(e) for e in E)
        auts = list(nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
        if best is None or len(auts) < len(best[0]): best = (auts, E)
    auts, E = best
    extra = [a for a in auts if any(a[v] not in (v, tau[v]) for v in range(n))]
    moved = sorted({v for a in extra for v in range(n) if a[v] not in (v, tau[v])})
    print(f"n={n} classes={len(S.classes())} min |Aut| over 40 colourings = {len(auts)}; vertices moved off their orbit: {moved}")
    if extra:
        a = extra[0]; print("   one extra automorphism:", {v: a[v] for v in range(n) if a[v] != v})
    k += 1
    if k >= 12: break
