#!/usr/bin/env python3
"""Round 90 CLOSE: second, separately written check of a witness line from ab_cards.py (no shared code).
Reads the first 'HIT ... edges [...]' line of a file.  Exact arithmetic (sympy rationals), VF2 for isomorphism,
and a direct check of the printed card maps when the file has them.
usage: verify_witness.py FILE"""
import sys, ast, re
import networkx as nx, sympy as sp
txt = open(sys.argv[1]).read().splitlines()
i0 = next(i for i, l in enumerate(txt) if l.startswith('HIT'))
E = ast.literal_eval(txt[i0].split('edges', 1)[1].strip())
n = 1 + max(max(e) for e in E)
Ap, Am, Bp, Bm = {0, 1}, {2, 3}, {4, 5}, {6, 7}
G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E)
# shape of the switch in G
for X, Y, full in ((Ap, Bm, True), (Am, Bp, True), (Ap, Bp, False), (Am, Bm, False)):
    assert all(G.has_edge(x, y) == full for x in X for y in Y)
K = G.copy()
K.remove_edges_from([(x, y) for x in Ap for y in Bm] + [(x, y) for x in Am for y in Bp])
K.add_edges_from([(x, y) for x in Ap for y in Bp] + [(x, y) for x in Am for y in Bm])
M = sp.Matrix(n, n, lambda i, j: int(G.has_edge(i, j)))
MK = sp.Matrix(n, n, lambda i, j: int(K.has_edge(i, j)))
def walks(Mx):
    w = sp.ones(n, 1); cols = []
    for _ in range(n + 1): cols.append(w); w = Mx * w
    return sp.Matrix.hstack(*cols)
W = walks(M); WK = walks(MK)
a = sp.Matrix([1, 1, -1, -1] + [0] * (n - 4)); b = sp.Matrix([0] * 4 + [1, 1, -1, -1] + [0] * (n - 8))
print('n =', n, ' edges =', G.number_of_edges())
print('walk rank of G =', W.rank(), ' corank =', n - W.rank())
print('a, b orthogonal to all walk vectors of G:', (a.T * W).is_zero_matrix and (b.T * W).is_zero_matrix)
print('K has the same walk vectors as G:', W == WK)
print('distinct walk profiles in G:', len({tuple(W[v, :]) for v in range(n)}), 'of', n)
print('G isomorphic to K:', nx.is_isomorphic(G, K))
print('Aut(G) trivial:', sum(1 for _ in zip(range(2), nx.algorithms.isomorphism.GraphMatcher(G, G).isomorphisms_iter())) == 1)
def card(H, v): return H.subgraph([u for u in H if u != v])
agree = [v for v in range(n) if nx.is_isomorphic(card(G, v), card(K, v))]
print('holes v with G - v isomorphic to K - v (VF2):', agree)
print('   in A:', [v for v in agree if v < 4], ' in B:', [v for v in agree if 4 <= v < 8], ' in R:', [v for v in agree if v >= 8])
# does any card of K match the deck of G at all?  (deck comparison, not index by index)
unmatched = [v for v in range(n) if not any(nx.is_isomorphic(card(G, v), card(K, u)) for u in range(n))]
print('cards of G with no isomorphic card of K at any index:', unmatched)
for l in txt[i0 + 1:]:
    m = re.match(r'\s*f_(\d+): (\{.*\})', l)
    if not m: break
    h = int(m.group(1)); f = ast.literal_eval(m.group(2))
    ok = sorted(f) == sorted(f.values()) == [v for v in range(n) if v != h] and all(
        K.has_edge(f[u], f[v]) == G.has_edge(u, v) for u in f for v in f if u != v)
    side = range(4, 8) if h < 4 else range(0, 4)
    cyc = [v for v in side]; four = len({f[v] for v in side} & set(side)) == 4 and all(f[f[v]] != v for v in side)
    into_hub = all(f[v] >= 8 for v in (range(0, 4) if h < 4 else range(4, 8)) if v != h)
    inv = all(f[f[v]] == v for v in f if v not in side)
    print(f'printed map at hole {h}: card map {ok}; 4-cycle on the other side {four}; rest of own side into hub {into_hub}; involution elsewhere {inv}')
