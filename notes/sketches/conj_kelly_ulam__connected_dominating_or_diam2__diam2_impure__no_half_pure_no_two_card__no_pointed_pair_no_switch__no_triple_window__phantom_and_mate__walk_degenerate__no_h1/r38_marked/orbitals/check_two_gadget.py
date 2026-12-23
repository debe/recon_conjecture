# One hand-built graph (25 vertices): two chiral Z3-gadgets (r35 check_halfswap gadget) joined through a hub.
# Reports: card-rigidity of J and of (J;C); deck comparison for the half-swap pair of Theorem F.
import networkx as nx
from networkx.algorithms import isomorphism as iso
def gadget(tag):
    E = []
    for i in range(3):
        t, u, v, l = (tag,'t',i), (tag,'u',i), (tag,'v',i), (tag,'l',i)
        E += [(t, (tag,'t',(i+1)%3)), (t, u), (u, v), (v, (tag,'t',(i+1)%3)), (u, l)]
    return E
hub = (0,'hub',0)
J = nx.Graph(); J.add_edges_from(gadget(1)); J.add_edges_from(gadget(2))
J.add_edges_from((hub, (1,'t',i)) for i in range(3)); J.add_edges_from((hub, (2,'u',i)) for i in range(3))
W = sorted(J.nodes, key=repr)
Gamma = list(iso.GraphMatcher(J, J).isomorphisms_iter())
C = frozenset({(1,'t',0), (2,'t',0)})
def img(m, X): return frozenset(m[v] for v in X)
def rigid(Cset, z):
    for v in W:
        if (z in Cset) != (v in Cset) or J.degree(z) != J.degree(v): continue
        H1 = J.subgraph([t for t in W if t != z]); H2 = J.subgraph([t for t in W if t != v])
        for m in iso.GraphMatcher(H1, H2).isomorphisms_iter():
            if img(m, Cset - {z}) != Cset - {v}: continue
            if {m[t] for t in J[z]} != set(J[v]): return False
    return True
rJ = [z for z in W if rigid(frozenset(), z)]
rC = [z for z in W if rigid(C, z)]
print('|Aut J| =', len(Gamma), ' J card-rigid at', len(rJ), 'of', len(W), 'vertices; (J;C) card-rigid at', len(rC))
print('degrees:', sorted(set(d for _, d in J.degree())))
def rot(tag, k): return {v: ((v[0], v[1], (v[2] + k) % 3) if v[0] == tag else v) for v in W}
def comp(m1, m2): return {v: m1[m2[v]] for v in W}
a = comp(rot(1, 1), rot(2, 1)); b = comp(rot(1, 1), rot(2, 2))
assert all(J.has_edge(a[u], a[v]) for u, v in J.edges) and all(J.has_edge(b[u], b[v]) for u, v in J.edges)
A = img(a, C); B = img(b, C)
def card_iso(P, z, Q, v):
    H1 = J.subgraph([t for t in W if t != z]); H2 = J.subgraph([t for t in W if t != v])
    X1, Y1 = P[0] - {z}, P[1] - {z}; X2, Y2 = Q[0] - {v}, Q[1] - {v}
    for m in iso.GraphMatcher(H1, H2).isomorphisms_iter():
        fX, fY = img(m, X1), img(m, Y1)
        if (fX, fY) == (X2, Y2) or (fX, fY) == (Y2, X2): return True
    return False
tab = [[J.degree(z) == J.degree(v) and card_iso((A, C), z, (B, C), v) for v in W] for z in W]
G2 = nx.Graph(); G2.add_nodes_from(('L', i) for i in range(len(W))); G2.add_nodes_from(('R', j) for j in range(len(W)))
G2.add_edges_from((('L', i), ('R', j)) for i in range(len(W)) for j in range(len(W)) if tab[i][j])
M = nx.bipartite.maximum_matching(G2, top_nodes=[('L', i) for i in range(len(W))])
print('half-swap pair a=(g,g), b=(g,g^-1): matched marked cards', len(M) // 2, 'of', len(W))
