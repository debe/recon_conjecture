#!/usr/bin/env python3
"""Round 55, line asym (fields_menu 7.2): ONE explicit witness W1 (no enumeration table).

W1 = bipartite double cover X1 x K2 of the minimal asymmetric graph X1 of
Schweitzer-Schweitzer (arXiv:1605.01320, Fig. 1: triangle abc, path b-d-e, pendant c-f).
Checked here by exact arithmetic / exhaustive automorphism listing of 10-vertex graphs:
  1. tau (sheet swap) is a fixed-point-free involutive automorphism of G (n = 12);
  2. real H1: rank(walk vectors, degree indicators) = number of tau-orbits = 6;
  3. the matching graph M_tau of the checked normal form is X1 (one triangle: not acyclic);
  4. the decorated quotient is rigid, but EVERY orbit deletion has a tau-commuting automorphism
     that is not orbitwise (hypothesis CO of checked found_pair_deletion_descent (a) fails at
     every orbit, so also the rigidity hypothesis of (b)), and among them a fixed-point-free
     involution w != tau (the exotic involution of C1.6(c)/C1.14(c): branch (alpha));
  5. Q = {ab} is not a cut; T = {a,b,c}; G^Q is NOT hypomorphic to G (sanity: W1 is a profile
     witness, not a counterexample).
"""
import itertools, sys
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from fractions import Fraction

names = "abcdef"
X1 = [(0, 1), (0, 2), (1, 2), (1, 3), (3, 4), (2, 5)]
m = 6; n = 12
def vid(i, e): return 2 * i + e
tau = lambda x: x ^ 1
orb = lambda x: x // 2

def cover(base_edges, neg):
    G = nx.Graph(); G.add_nodes_from(range(n))
    for (i, j) in base_edges:
        s = 1 if (min(i, j), max(i, j)) in neg else 0
        for e in (0, 1): G.add_edge(vid(i, e), vid(j, e ^ s))
    return G

allneg = set(X1)
G = cover(X1, allneg)                      # all edges negative: X1 x K2
assert nx.is_connected(G)
# 1
assert all(G.has_edge(tau(x), tau(y)) == G.has_edge(x, y) for x in range(n) for y in range(n))
# 2  exact rank over Q
def rank(rows):
    rows = [[Fraction(v) for v in r] for r in rows]; rk = 0
    for c in range(len(rows[0])):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        rows[rk] = [v / rows[rk][c] for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                f = rows[i][c]; rows[i] = [a - f * b for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk
def h1rank(H, N):
    vecs = []; w = [1] * N
    for _ in range(N):
        vecs.append(w[:]); w = [sum(w[y] for y in H[x]) for x in range(N)]
    deg = [H.degree(x) for x in range(N)]
    for d in set(deg): vecs.append([1 if deg[x] == d else 0 for x in range(N)])
    return rank(vecs)
r = h1rank(G, n)
print("W1: n =", n, "orbits =", m, "rank(walk+degree) =", r); assert r == m
# 3  M_tau on representatives (even vertices)
M = {(i, j) for i in range(m) for j in range(i + 1, m)
     if G.has_edge(2 * i, 2 * j) != G.has_edge(2 * i, 2 * j + 1)}
assert M == set(X1); print("M_tau = X1, cyclic:", not nx.is_forest(nx.Graph(list(M))))
# quotient rigidity (unsigned types are 0 / matching here, no decoration)
Xg = nx.Graph(X1); Xg.add_nodes_from(range(m))
assert sum(1 for _ in GraphMatcher(Xg, Xg).isomorphisms_iter()) == 1
# 4
for i in range(m):
    keep = [x for x in range(n) if orb(x) != i]
    H = G.subgraph(keep)
    autos = list(GraphMatcher(H, H).isomorphisms_iter())
    com = [a for a in autos if all(a[tau(x)] == tau(a[x]) for x in keep)]
    nonorb = [a for a in com if any(orb(a[x]) != orb(x) for x in keep)]
    exotic = [a for a in nonorb if all(a[a[x]] == x for x in keep) and all(a[x] != x for x in keep)]
    Xi = Xg.subgraph([j for j in range(m) if j != i])
    q = sum(1 for _ in GraphMatcher(Xi, Xi).isomorphisms_iter())
    print(f"  orbit {names[i]}: |Aut(G-P)| = {len(autos)}, tau-commuting = {len(com)}, "
          f"non-orbitwise = {len(nonorb)}, exotic fpf involutions = {len(exotic)}, |Aut(X1-{names[i]})| = {q}")
    assert nonorb and exotic and q > 1
# 5
def is_cut(edges, Q):
    H = nx.Graph(list(edges)); col = {}
    for s in H.nodes:
        if s in col: continue
        col[s] = 0; st = [s]
        while st:
            p = st.pop()
            for q in H[p]:
                want = col[p] ^ ((min(p, q), max(p, q)) in Q)
                if q not in col: col[q] = want; st.append(q)
                elif col[q] != want: return False
    return True
Q = {(0, 1)}
assert not is_cut(M, Q)
T = [i for i in range(m) if is_cut({e for e in M if i not in e}, {e for e in Q if i not in e})]
print("Q = {ab} not a cut; T =", "".join(names[i] for i in T))
K = cover(X1, allneg - Q)
iso_cards = sum(nx.is_isomorphic(G.subgraph([y for y in range(n) if y != x]),
                                 K.subgraph([y for y in range(n) if y != x])) for x in range(n))
print("aligned cards G-v, K-v isomorphic at", iso_cards, "of", n, "vertices; K connected:", nx.is_connected(K))
assert iso_cards < n
print("W1 OK")
