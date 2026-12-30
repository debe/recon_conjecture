#!/usr/bin/env python3
"""Round 89 DESIGN: port scheme on a parity core that colour refinement cannot read.
Base K4; every gadget has its 3 internal edges and one port pair; the core group acts on the 4 port pairs by even
flips. G: every port on '+', K: port 0 moved to '-'."""
import sys, itertools, collections
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher, categorical_node_match
def crn(G, table={}):
    col = {v: 0 for v in G}
    for _ in range(len(G)):
        col = {v: table.setdefault((col[v], tuple(sorted(col[u] for u in G[v]))), len(table) + 1) for v in G}
    return col
def build(tw):
    G = nx.Graph(); B = range(4)
    inc = {b: [frozenset((b, c)) for c in B if c != b] + [('P', b)] for b in B}
    for b in B:
        for r in range(0, 5, 2):
            for S in itertools.combinations(inc[b], r):
                m = ('m', b, frozenset(S))
                for e in inc[b]: G.add_edge(m, ('e', e, e in S))
        G.add_edge(('port', b), ('e', ('P', b), tw and b == 0))
    return G
def iso(A, B):
    ca, cb = crn(A), crn(B)
    if sorted(ca.values()) != sorted(cb.values()): return False
    A, B = A.copy(), B.copy()
    nx.set_node_attributes(A, ca, 'c'); nx.set_node_attributes(B, cb, 'c')
    return GraphMatcher(A, B, node_match=categorical_node_match('c', 0)).is_isomorphic()
card = lambda G, v: G.subgraph(set(G) - {v}).copy()
G, K = build(False), build(True)
h = lambda X: tuple(sorted(crn(X).values()))
print('n', len(G), 'edges', G.size(), K.size(), 'CR(G)=CR(K)', h(G) == h(K), 'CR classes', len(set(crn(G).values())),
      'K~G', iso(G, K), flush=True)
HG, HK = collections.Counter(h(card(G, v)) for v in G), collections.Counter(h(card(K, v)) for v in K)
print('cards with CR partner', sum((HG & HK).values()), 'of', len(G), flush=True)
kind = lambda v: v[0] if v[0] != 'e' else ('port pair ' if isinstance(v[1], tuple) else 'inner pair ') + str(v[2])
cg = crn(G); seen = {}
for v in sorted(G, key=str):
    if cg[v] in seen: seen[cg[v]][1] += 1; continue
    cv = card(G, v); hv = h(cv)
    seen[cg[v]] = [(kind(v), [kind(w) for w in K if h(card(K, w)) == hv and iso(cv, card(K, w))][:1]), 1]
for (k, c), m in seen.values(): print('class', k, 'size', m, 'isomorphic card of K at', c or None, flush=True)
