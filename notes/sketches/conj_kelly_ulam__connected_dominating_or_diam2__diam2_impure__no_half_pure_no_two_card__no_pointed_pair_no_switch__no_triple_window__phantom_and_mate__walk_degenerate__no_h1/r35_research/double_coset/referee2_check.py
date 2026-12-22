# Referee 2 controls (hand-built graphs only; no enumeration, no sampling).
# Part A: independent re-check of the k = 2 half-swap pair of check_halfswap.py, with the
#         repository canonical form (tools/search/small_graphs.py) instead of networkx VF2.
# Part B: two hand-built members of Theorem 14's class (J = 3K, degree gap, hole-swapping)
#         that satisfy the leaf's first three conjuncts: G, G^c connected, edist <= 2 in both.
import sys, os, itertools
from functools import lru_cache
import networkx as nx, sympy as sp
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), *(['..'] * 5)))
sys.path.insert(0, os.path.join(ROOT, 'tools', 'search'))
from small_graphs import canon, card

# ---------------- Part A ----------------
def Kedges(off):
    E = []
    t = lambda i: off + i % 3; u = lambda i: off + 3 + i % 3
    v = lambda i: off + 6 + i % 3; l = lambda i: off + 9 + i % 3
    for i in range(3):
        E += [(t(i), t(i + 1)), (t(i), u(i)), (u(i), v(i)), (v(i), t(i + 1)), (u(i), l(i))]
    return E
EJ = Kedges(0) + Kedges(12); X, Y = 24, 25
def build(Ax, Cy):
    g = nx.Graph(EJ); g.add_nodes_from([X, Y])
    g.add_edges_from((X, a) for a in Ax); g.add_edges_from((Y, c) for c in Cy); return g
G = build([1, 13], [0, 12]); H = build([1, 12], [0, 13])
print('A: canon(G) == canon(H):', canon(G) == canon(H))
dG = sorted(canon(card(G, v)) for v in G); dH = sorted(canon(card(H, v)) for v in H)
from collections import Counter
cG, cH = Counter(dG), Counter(dH)
print('A: common cards (multiset intersection):', sum((cG & cH).values()), 'of', len(dG))
print('A: G-x = H-x, G-y ~ H-y:', canon(card(G, X)) == canon(card(H, X)), canon(card(G, Y)) == canon(card(H, Y)))
lam = sp.symbols('lam')
def cpoly(g):
    M = sp.Matrix(nx.to_numpy_array(g, nodelist=sorted(g), dtype=int))
    return sp.Poly(M.charpoly(lam).as_expr(), lam).all_coeffs()
print('A: charpoly coefficient lists equal:', cpoly(G) == cpoly(H))
def matchpoly(g):  # m(G) = m(G-v) + sum_{u~v} m(G-u-v), memo on vertex sets
    adj = {v: set(g[v]) for v in g}
    @lru_cache(None)
    def m(S):
        if not S: return (1,)
        v = min(S); R = S - {v}; out = list(m(R))
        for u in adj[v] & R:
            sub = m(R - {u}); out += [0] * max(0, len(sub) + 1 - len(out))
            for k, c in enumerate(sub): out[k + 1] += c
        return tuple(out)
    return m(frozenset(g))
print('A: matching polynomials equal:', matchpoly(G) == matchpoly(H))
print('A: spanning trees:', round(nx.number_of_spanning_trees(G)), round(nx.number_of_spanning_trees(H)))
degG = {w: G.degree(w) for w in range(24)}; degH = {w: H.degree(w) for w in range(24)}
print('A: W-degrees identical in G and H:', degG == degH)

# ---------------- Part B ----------------
def leaf_instance(Kg, A1, C1, k=3, name=''):
    m = Kg.number_of_nodes()
    J = nx.disjoint_union_all([Kg] * k)
    x, y = 'x', 'y'
    A = set(A1) | set(range(m, k * m)); C = set(C1) | set(range(m, k * m))
    G = J.copy(); G.add_nodes_from([x, y])
    G.add_edges_from((x, a) for a in A); G.add_edges_from((y, c) for c in C)  # eps = 0
    Gc = nx.complement(G)
    dmax = lambda g: max(max(d.values()) for _, d in nx.all_pairs_shortest_path_length(g))
    delta = G.degree(x)
    gap = all(G.degree(w) not in (delta - 1, delta, delta + 1) for w in J)
    swap = canon(card(G, x)) == canon(card(G, y))
    twins = set(G[x]) - {y} == set(G[y]) - {x}
    # card-rigid nowhere: for each z, count completions N inside the damaged component
    def nonrigid_all():
        cK = canon(Kg)
        for z in Kg:
            Kz = Kg.copy(); Kz.remove_node(z); rest = list(Kz)
            cnt = 0
            for r in range(len(rest) + 1):
                for N in itertools.combinations(rest, r):
                    T = Kz.copy(); T.add_node('z'); T.add_edges_from(('z', w) for w in N)
                    if canon(nx.convert_node_labels_to_integers(T)) == cK: cnt += 1
            if cnt < 2: return False
        return True
    print(f'B[{name}]: n={G.number_of_nodes()} G conn={nx.is_connected(G)} Gc conn={nx.is_connected(Gc)}'
          f' diam G={dmax(G)} diam Gc={dmax(Gc)} deg x=deg y={delta}={G.degree(y)} gap={gap}'
          f' G-x~G-y={swap} twins={twins} K card-rigid nowhere={nonrigid_all()}')
leaf_instance(nx.cycle_graph(5), [2, 3, 4], [0, 1, 2], name='K=C5')
P5c = nx.complement(nx.path_graph(5))          # vertices 0..4, path 0-1-2-3-4 complemented
leaf_instance(P5c, [1, 2, 4], [0, 2, 3], name='K=co-P5')   # A1 = g C1, g: i -> 4-i
