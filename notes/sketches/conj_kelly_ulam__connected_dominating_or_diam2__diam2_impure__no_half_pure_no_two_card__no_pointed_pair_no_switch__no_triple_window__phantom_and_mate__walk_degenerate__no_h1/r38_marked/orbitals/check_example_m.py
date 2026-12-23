# Example M of r38_marked/orbitals: one hand-built graph, no enumeration or sampling.
# J = K4 on {1,2,3,4} plus a vertex 0 (= z) joined to 1 and 2.
import itertools, networkx as nx
from networkx.algorithms import isomorphism as iso

J = nx.Graph()
J.add_edges_from(itertools.combinations([1, 2, 3, 4], 2))
J.add_edges_from([(0, 1), (0, 2)])
W = sorted(J.nodes)

def auts(G):
    return [m for m in iso.GraphMatcher(G, G).isomorphisms_iter()]

Gamma = auts(J)
print('|Aut J| =', len(Gamma), sorted(tuple(sorted(m.items())) for m in Gamma))
C = frozenset({1, 3})
Omega = {frozenset(m[v] for v in C) for m in Gamma}
print('Omega =', sorted(map(sorted, Omega)), ' |S| =', sum(1 for m in Gamma if frozenset(m[v] for v in C) == C))

def pair_orbit(P):
    return {frozenset(frozenset(m[v] for v in X) for X in P) for m in Gamma}

def marked_card(P, z):
    H = J.subgraph([v for v in W if v != z]).copy()
    X, Y = [X - {z} for X in P]
    return H, X, Y

def card_iso(P, z, Q, v):
    H1, X1, Y1 = marked_card(P, z)
    H2, X2, Y2 = marked_card(Q, v)
    for m in iso.GraphMatcher(H1, H2).isomorphisms_iter():
        fX = frozenset(m[t] for t in X1); fY = frozenset(m[t] for t in Y1)
        if {fX, fY} == {frozenset(X2), frozenset(Y2)} and (fX, fY) in ((frozenset(X2), frozenset(Y2)), (frozenset(Y2), frozenset(X2))):
            return m
    return None

A = frozenset({1, 4}); B = frozenset({2, 3})
P = (A, C); Q = (B, C)
print('same symmetrised orbital:', frozenset(P) in pair_orbit(Q))
print('card map at z=0 -> v=0:', card_iso(P, 0, Q, 0))
# does it extend?  compare with Gamma
m = card_iso(P, 0, Q, 0); m2 = dict(m); m2[0] = 0
print('extends to Aut(J):', any(all(g[k] == m2[k] for k in W) for g in Gamma))
# full deck comparison (bipartite matching by classes)
cls = [[card_iso(P, z, Q, v) is not None for v in W] for z in W]
print('iso table rows z (A,C) vs columns v (B,C):')
for z, row in zip(W, cls): print(z, [int(t) for t in row])
G2 = nx.Graph(); G2.add_nodes_from(('L', z) for z in W); G2.add_nodes_from(('R', v) for v in W)
G2.add_edges_from((('L', z), ('R', v)) for i, z in enumerate(W) for j, v in enumerate(W) if cls[i][j])
M = nx.bipartite.maximum_matching(G2, top_nodes=[('L', z) for z in W])
print('matched cards:', len(M) // 2, 'of', len(W))
# single-colour rigidity of (J;C) at each z
def col_rigid(Cset, z):
    for v in W:
        if (z in Cset) != (v in Cset): continue
        H1 = J.subgraph([t for t in W if t != z]); H2 = J.subgraph([t for t in W if t != v])
        for m in iso.GraphMatcher(H1, H2).isomorphisms_iter():
            if frozenset(m[t] for t in Cset - {z}) != Cset - {v}: continue
            if {m[t] for t in J[z]} != set(J[v]): return False
    return True
print('(J;C) card-rigid at z:', {z: col_rigid(C, z) for z in W})
print('J card-rigid at z   :', {z: col_rigid(frozenset(), z) for z in W})
