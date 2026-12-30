#!/usr/bin/env python3
"""Round 90 CLOSE: test of the paper-derived shape of card maps when q = 2.  Input: HIT lines of ab_cards.py run WITHOUT
--exotic (corank-two graphs in normal form whose card at hole 0 agrees).  For each, list ALL isomorphisms G-0 -> K-0 (VF2)
and test: 4-cycle on B whose square flips b, involution off B, A-0 mapped into the hub."""
import sys, ast, networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
tot = bad = maps = 0
for l in open(sys.argv[1]):
    if not l.startswith('HIT'): continue
    E = ast.literal_eval(l.split('edges', 1)[1].strip()); n = 1 + max(max(e) for e in E)
    G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E); K = G.copy()
    K.remove_edges_from([(x, y) for x in (0, 1) for y in (6, 7)] + [(x, y) for x in (2, 3) for y in (4, 5)])
    K.add_edges_from([(x, y) for x in (0, 1) for y in (4, 5)] + [(x, y) for x in (2, 3) for y in (6, 7)])
    b = {4: 1, 5: 1, 6: -1, 7: -1}; tot += 1
    V = [v for v in range(n) if v != 0]
    for f in GraphMatcher(G.subgraph(V), K.subgraph(V)).isomorphisms_iter():
        maps += 1
        ok = all(f[y] in b and f[f[y]] in b and b[f[f[y]]] == -b[y] for y in b) and all(f[f[v]] == v for v in V if v not in b) \
             and all(f[x] >= 8 for x in (1, 2, 3))
        bad += not ok
    if tot >= 400: break
print('graphs', tot, 'card maps at hole 0 in total', maps, 'not of the derived shape', bad)
