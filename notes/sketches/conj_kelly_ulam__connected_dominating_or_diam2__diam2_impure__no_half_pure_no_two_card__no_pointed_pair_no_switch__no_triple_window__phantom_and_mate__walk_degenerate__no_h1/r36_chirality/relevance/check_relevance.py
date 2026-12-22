"""Controls for r36 line "relevance" (notebook.md in this directory). Evidence only.

No graph enumeration or sampling. Part A is an exhaustive check of a multiset identity
(Lemma 3, pure algebra, no graphs). Parts B-D use named or hand-built structures only.
"""
import itertools
from collections import Counter

import networkx as nx
from networkx.algorithms.isomorphism import DiGraphMatcher, GraphMatcher

# ---------------------------------------------------------------- Part A: Lemma 3
# types: u/U and p/P are chiral bar-pairs, s is achiral.
BAR = {"u": "U", "U": "u", "p": "P", "P": "p", "s": "s"}
TYPES = sorted(BAR)


def bar(M):
    return tuple(sorted(BAR[t] for t in M))


def orb(M):
    return min(M, bar(M))


def lemma3_holds(X):
    """X: tuple of multisets. If {orb(M+u)} over X equals the same over bar(X), then X = bar(X)."""
    left = Counter(orb(tuple(sorted(M + ("u",)))) for M in X)
    right = Counter(orb(tuple(sorted(bar(M) + ("u",)))) for M in X)
    if left != right:
        return True
    return Counter(X) == Counter(bar(M) for M in X)


multisets = [tuple(c) for r in range(0, 4) for c in itertools.combinations_with_replacement(TYPES, r)]
bad = 0
n_tested = 0
n_hyp = 0
for size in range(1, 4):
    for X in itertools.combinations_with_replacement(multisets, size):
        n_tested += 1
        left = Counter(orb(tuple(sorted(M + ("u",)))) for M in X)
        right = Counter(orb(tuple(sorted(bar(M) + ("u",)))) for M in X)
        n_hyp += left == right
        if not lemma3_holds(X):
            bad += 1
print(f"A. Lemma 3 (cancellation of a chiral component): {n_tested} families X tested, "
      f"hypothesis true in {n_hyp}, violations {bad}")

# ---------------------------------------------------------------- helpers for coloured graphs


def col_graph(edges, nodes, A, C):
    g = nx.Graph()
    g.add_nodes_from(nodes)
    g.add_edges_from(edges)
    for v in g:
        g.nodes[v]["c"] = (v in A, v in C)
    return g


def iso_ordered(g, h):
    return GraphMatcher(g, h, node_match=lambda a, b: a["c"] == b["c"]).is_isomorphic()


def iso_reversed(g, h):
    return GraphMatcher(g, h, node_match=lambda a, b: a["c"] == b["c"][::-1]).is_isomorphic()


def iso_swap(g, h):
    return iso_ordered(g, h) or iso_reversed(g, h)


def cards(g):
    return [g.subgraph([w for w in g if w != v]).copy() for v in g]


def common(da, db, iso):
    used, n = set(), 0
    for a in da:
        for i, b in enumerate(db):
            if i not in used and iso(a, b):
                used.add(i)
                n += 1
                break
    return n


# ---------------------------------------------------------------- Part B: the r35 component
def K12(off):
    E = []
    t = lambda i: off + i % 3
    u = lambda i: off + 3 + i % 3
    v = lambda i: off + 6 + i % 3
    l = lambda i: off + 9 + i % 3
    for i in range(3):
        E += [(t(i), t(i + 1)), (t(i), u(i)), (u(i), v(i)), (v(i), t(i + 1)), (u(i), l(i))]
    return E


t_fwd = col_graph(K12(0), range(12), {1}, {0})
t_rev = col_graph(K12(0), range(12), {0}, {1})
print("B. r35 component (K; {t1}, {t0}), |K| = 12:")
print("   achiral (exchanging automorphism):", iso_ordered(t_fwd, t_rev))
kc = common(cards(t_fwd), cards(t_rev), iso_ordered)
print(f"   ordered-coloured cards in common with the reversal: {kc} of 12 (Kelly-achiral iff 12)")
J = K12(0) + K12(12)
dbl = col_graph(J, range(24), {1, 13}, {0, 12})
hs = col_graph(J, range(24), {1, 12}, {0, 13})
print("   swap-coloured t+t iso t+bar(t):", iso_swap(dbl, hs))
mc = common(cards(dbl), cards(hs), iso_swap)
print(f"   marked cards in common, t+t against t+bar(t): {mc} of 24 "
      f"(Theorem 4 predicts < 24 because t is not Kelly-achiral)")

# ---------------------------------------------------------------- Part C: Stockmeyer tournaments


def odd(x):
    while x % 2 == 0:
        x //= 2
    return x


def T(k, first_odd):
    m = 2 ** k
    g = nx.DiGraph()
    g.add_nodes_from(range(1, m + 1))
    for i in range(1, m + 1):
        for j in range(1, m + 1):
            if i != j and odd(j - i) % 4 == 1:
                g.add_edge(i, j)
    for v in g:
        g.nodes[v]["c"] = (v % 2 == 1, v % 2 == 0) if first_odd else (v % 2 == 0, v % 2 == 1)
    return g


def diso(g, h):
    return DiGraphMatcher(g, h, node_match=lambda a, b: a["c"] == b["c"]).is_isomorphic()


def dcards(g):
    return [nx.DiGraph(g.subgraph([w for w in g if w != v])) for v in g]


print("C. bicoloured Stockmeyer tournament (T_k; Odd, Even) against (T_k; Even, Odd):")
for k in (2, 3, 4):
    a, b = T(k, True), T(k, False)
    m = 2 ** k
    plain = nx.DiGraph(a.edges())
    n_aut = sum(1 for _ in DiGraphMatcher(plain, plain).isomorphisms_iter())
    print(f"   k={k}: |Aut T_k| = {n_aut}, achiral {diso(a, b)}, ordered-coloured cards in "
          f"common {common(dcards(a), dcards(b), diso)} of {m}")

# ---------------------------------------------------------------- Part D: clause 12 at (x, y)
# referee_2's instances: J = 3K, K = C5 or co-P5, C1 = given, A1 = g C1, K2, K3 inside A and C.


def instance(Kedges, C1, B_sets):
    """G(B, C) with J = 3K on vertices (i, v); x = 'x', y = 'y'; eps = 0."""
    g = nx.Graph()
    for i in range(3):
        g.add_nodes_from((i, v) for v in range(5))
        g.add_edges_from(((i, a), (i, b)) for a, b in Kedges)
    C = {(0, v) for v in C1} | {(i, v) for i in (1, 2) for v in range(5)}
    g.add_edges_from(("y", w) for w in C)
    g.add_edges_from(("x", w) for w in B_sets)
    return g


def local_data(g):
    return sorted((g.degree(v), sum(g.degree(w) for w in g[v])) for v in g)


for name, Kedges, C1, A1 in (
    ("C5", [(i, (i + 1) % 5) for i in range(5)], {0, 1, 2}, {2, 3, 4}),
    ("co-P5", [(a, b) for a in range(5) for b in range(a + 2, 5)], {0, 2, 3}, {1, 2, 4}),
):
    Kg = nx.Graph()
    Kg.add_nodes_from(range(5))
    Kg.add_edges_from(Kedges)
    auts = [m for m in GraphMatcher(Kg, Kg).isomorphisms_iter()]
    orbitC1 = {frozenset(m[v] for v in C1) for m in auts}
    assert frozenset(A1) in orbitC1
    full = {i: {(i, v) for v in range(5)} for i in range(3)}
    A = {(0, v) for v in A1} | full[1] | full[2]
    G = instance(Kedges, C1, A)
    # Omega = Aut(J).C : a translate of C1 in one component, the other two components full
    Omega = [{(i, v) for v in S} | set().union(*(full[j] for j in range(3) if j != i))
             for i in range(3) for S in orbitC1]
    same_data, same_data_iso = 0, 0
    for B in Omega:
        H = instance(Kedges, C1, B)
        if local_data(H) == local_data(G):
            same_data += 1
            same_data_iso += nx.is_isomorphic(G, H)
    print(f"D. J = 3*{name}: |Omega| = {len(Omega)}, B with the (degree, neighbour-degree-sum) "
          f"data of G: {same_data}, of which G(B,C) iso G: {same_data_iso}")
