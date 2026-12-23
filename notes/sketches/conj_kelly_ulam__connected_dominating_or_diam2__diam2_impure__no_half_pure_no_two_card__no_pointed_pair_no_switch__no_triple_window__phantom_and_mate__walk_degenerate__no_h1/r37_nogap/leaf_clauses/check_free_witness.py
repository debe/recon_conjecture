"""Sanity control for Lemma FW (free witnesses) on ONE hand-built graph.
Not a search: a single explicit graph G = G* - u0, where G* is a hand-built
graph on 15 vertices with a cyclic automorphism of order 5 (Harary-Palmer /
Kocay construction of removal-similar vertices). Checks, for every card
isomorphism theta : G - x -> G - y:
  (1) level balance of N = N(x) and N' = theta^-1 N(y) in F = G - x,
  (2) walk balance  1_N . A_F^k 1 = 1_N' . A_F^k 1  for k < n,
  (3) the degree formula for a = theta^-1(x), and the Kocay path,
  (4) the clash pairs used for the clauses N1 and N3,
  (5) the two integral-H1 vectors e_x - e_y and 1_A - 1_C (Claim 10).
"""
import itertools, sys
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
import numpy as np

m = 5
Gs = nx.Graph()
U = [("u", i) for i in range(m)]
for i in range(m):
    u, v, w = ("u", i), ("v", i), ("w", i)
    Gs.add_edge(u, ("u", (i + 1) % m))
    Gs.add_edge(v, u); Gs.add_edge(v, ("u", (i + 1) % m))
    Gs.add_edge(w, v); Gs.add_edge(w, ("u", (i + 2) % m))
autG = list(GraphMatcher(Gs, Gs).isomorphisms_iter())
print("G*: n =", Gs.number_of_nodes(), "|Aut| =", len(autG))
G = Gs.copy(); G.remove_node(("u", 0))
x, y = ("u", 1), ("u", m - 1)
d = G.degree(x); assert d == G.degree(y)
eps = int(G.has_edge(x, y))
print("G: n =", G.number_of_nodes(), "deg x = deg y =", d, "eps =", eps,
      "twins:", set(G[x]) - {y} == set(G[y]) - {x})
print("degree sequence:", sorted(dict(G.degree()).values()))
autGG = list(GraphMatcher(G, G).isomorphisms_iter())
print("|Aut G| =", len(autGG), " x,y similar:", any(p[x] == y for p in autGG))
F = G.copy(); F.remove_node(x)
Fy = G.copy(); Fy.remove_node(y)
isos = list(GraphMatcher(F, Fy).isomorphisms_iter())
print("number of card isomorphisms G-x -> G-y:", len(isos))
assert isos
nodes = list(F.nodes()); idx = {v: i for i, v in enumerate(nodes)}
A = nx.to_numpy_array(F, nodelist=nodes, dtype=object)
one = np.array([1] * len(nodes), dtype=object)
N = set(G[x])
ok = True
for th in isos:
    inv = {v: k for k, v in th.items()}
    a = inv[x]
    assert G.degree(a) == d - eps + int(G.has_edge(a, x))
    Np = {inv[v] for v in G[y]}
    ext = (Np == N)
    # (1) level balance
    lv = lambda S: sorted(F.degree(v) for v in S)
    lev = lv(N) == lv(Np)
    # (2) walk balance
    w = one.copy(); wb = True
    for k in range(len(nodes)):
        if sum(w[idx[v]] for v in N) != sum(w[idx[v]] for v in Np): wb = False
        w = A.dot(w)
    # (3) Kocay path y -> theta y -> ... -> x
    path = [y]
    while path[-1] != x: path.append(th[path[-1]])
    l = len(path) - 1
    c = [int(G.has_edge(path[0], path[s])) for s in range(l + 1)]
    circ = all(int(G.has_edge(path[i], path[j])) == c[j - i]
               for i in range(l + 1) for j in range(i + 1, l + 1))
    degs = all(G.degree(path[i]) == d + sum(c[1:i + 1]) - sum(c[l - i + 1:l + 1])
               for i in range(l + 1))
    # (4) clash pairs: v in N \ N' and v in N' \ N
    cl = True
    for v in N - Np:
        if not (G.has_edge(x, v) and not G.has_edge(y, th[v])): cl = False
    for v in Np - N:
        if not ((not G.has_edge(x, v)) and G.has_edge(y, th[v])): cl = False
    for j in set(F.degree(v) for v in N - Np):
        if not any(F.degree(v) == j for v in Np - N): cl = False
    print(" theta: a =", a, "l =", l, "extends:", ext, "|N \\ N'| =", len(N - Np),
          "level:", lev, "walk:", wb, "path circulant:", circ, "path degrees:", degs,
          "clash:", cl)
    ok = ok and lev and wb and circ and degs and cl
# (5) Claim 10: f1 = e_x - e_y and f2 = 1_A - 1_C are orthogonal to all walk
#     vectors A_G^k 1 and to all degree-class indicators of G; f2 != 0.
gn = list(G.nodes()); gi = {v: i for i, v in enumerate(gn)}
AG = nx.to_numpy_array(G, nodelist=gn, dtype=object)
Aset = set(G[x]) - {y}; Cset = set(G[y]) - {x}
f1 = np.array([0] * len(gn), dtype=object); f1[gi[x]] = 1; f1[gi[y]] = -1
f2 = np.array([int(v in Aset) - int(v in Cset) for v in gn], dtype=object)
h1 = True
wv = np.array([1] * len(gn), dtype=object)
for k in range(len(gn) + 1):
    if f1.dot(wv) != 0 or f2.dot(wv) != 0: h1 = False
    wv = AG.dot(wv)
for j in set(dict(G.degree()).values()):
    ind = np.array([int(G.degree(v) == j) for v in gn], dtype=object)
    if f1.dot(ind) != 0 or f2.dot(ind) != 0: h1 = False
print("f1, f2 in integral H1:", h1, " f2 nonzero:", any(f2 != 0),
      " A f1 = f2 - eps f1:", all(AG.dot(f1) == f2 - eps * f1))
ok = ok and h1 and any(f2 != 0)
print("ALL CHECKS PASS" if ok else "FAILURE")
sys.exit(0 if ok else 1)
