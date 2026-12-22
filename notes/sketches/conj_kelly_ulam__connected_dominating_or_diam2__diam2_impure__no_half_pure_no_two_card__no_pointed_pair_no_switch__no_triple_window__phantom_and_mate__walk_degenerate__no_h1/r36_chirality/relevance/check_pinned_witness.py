"""Control for Theorem 13 / Witnesses 13a, 13b of notebook.md (r36 line "relevance").

Evidence only. Two hand-built graphs (20 and 19 vertices). No enumeration, no sampling.

Each witness checks that the leaf's first three conjuncts (G connected, complement
connected, both diameters <= 2) are compatible with a *pinned* half-swap configuration:
  X = {x, y} + S degree-marked, G - X = K1 + K2 (two paths), both pinned-bicoloured
  components chiral, every pin essential (forgetting it makes one component achiral),
  G^hs has the degree sequence of G and is not isomorphic to G.
It also reports which cards of G and G^hs agree (the components are not Kelly-achiral, so
the decks must differ; this is a consistency check of Theorem 13(b), not a new fact).
"""
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher, categorical_node_match

NM = categorical_node_match("c", None)


def path(tag, m):
    return [(tag, i) for i in range(1, m + 1)]


def pick(tag, idx):
    return {(tag, i) for i in idx}


def run(name, K1, K2, A1, C1, A2, C2, pins, x_edges):
    """pins: dict s -> N(s) in W ; x_edges: edges inside X."""
    W = K1 + K2
    S = sorted(pins)
    X = ["x", "y"] + S

    def build(A, C):
        G = nx.Graph()
        G.add_nodes_from(W + X)
        for K in (K1, K2):
            G.add_edges_from(zip(K, K[1:]))
        G.add_edges_from(("x", w) for w in A)
        G.add_edges_from(("y", w) for w in C)
        for s in S:
            G.add_edges_from((s, w) for w in pins[s])
        G.add_edges_from(x_edges)
        return G

    G = build(A1 | A2, C1 | C2)
    Ghs = build(A1 | C2, C1 | A2)
    Gc = nx.complement(G)
    print("==", name, "n =", G.number_of_nodes())
    print("G connected:", nx.is_connected(G), " complement connected:", nx.is_connected(Gc))
    print("diam G:", nx.diameter(G), " diam complement:", nx.diameter(Gc))
    deg = dict(G.degree())
    special = {v: deg[v] for v in X}
    print("special degrees:", special, " W-degrees:", sorted(set(deg[w] for w in W)))
    ok_mark = (
        deg["x"] == deg["y"]
        and all(abs(deg[w] - special[v]) >= 2 for w in W for v in X)
        and all(abs(deg[s] - deg[r]) >= 2 for s in S for r in S if s != r)
        and all(abs(deg[s] - deg["x"]) >= 2 for s in S)
    )
    print("degree-marked:", ok_mark)
    print("x, y twins on S:", all(G.has_edge("x", s) == G.has_edge("y", s) for s in S))
    print("components of G - X:", nx.number_connected_components(G.subgraph(W)))
    print("same degree sequence G, G^hs:",
          sorted(d for _, d in G.degree()) == sorted(d for _, d in Ghs.degree()))

    def coloured(K, A, C, ps):
        H = nx.Graph()
        H.add_nodes_from(K)
        H.add_edges_from(zip(K, K[1:]))
        for w in K:
            H.nodes[w]["c"] = (w in A, w in C) + tuple(w in pins[s] for s in ps)
        return H

    def achiral(K, A, C, ps):
        return GraphMatcher(coloured(K, A, C, ps), coloured(K, C, A, ps), node_match=NM).is_isomorphic()

    for cname, K, A, C in (("K1", K1, A1, C1), ("K2", K2, A2, C2)):
        row = ["all pins: %s" % achiral(K, A, C, S)]
        row += ["forgetting %s: %s" % (s, achiral(K, A, C, [r for r in S if r != s])) for s in S]
        row += ["no pins: %s" % achiral(K, A, C, [])]
        print(cname, "achiral with", " | ".join(row))
    print("G isomorphic to G^hs:", nx.is_isomorphic(G, Ghs))

    # greedy matching of cards up to isomorphism (maximum, since isomorphism is an equivalence)
    cards2 = [(v, Ghs.subgraph([u for u in Ghs if u != v])) for v in Ghs]
    used, matched = set(), []
    for v in G:
        c1 = G.subgraph([u for u in G if u != v])
        for j, (u, c2) in enumerate(cards2):
            if j not in used and c1.number_of_edges() == c2.number_of_edges() and nx.is_isomorphic(c1, c2):
                used.add(j)
                matched.append(v)
                break
    print("cards of G matched to cards of G^hs:", len(matched), "of", G.number_of_nodes(),
          "at", sorted(str(v) for v in matched))


# Witness 13a: two pins. Reversal i -> 9 - i exchanges A_i and C_i.
K1, K2 = path("z", 8), path("v", 8)
A1, C1 = pick("z", (1, 4, 6)), pick("z", (8, 5, 3))
A2, C2 = pick("v", (1, 4, 6)), pick("v", (8, 5, 3))
run("Witness 13a (|S| = 2)", K1, K2, A1, C1, A2, C2,
    {"s1": (set(K1) - pick("z", (1, 4))) | set(K2), "s2": set(K1) | (set(K2) - A2)},
    [("x", "y"), ("s1", "x"), ("s1", "y")])

# Witness 13b: one pin, not adjacent to x, y. K1 is achiral without the pin, K2 is chiral.
A1, C1 = pick("z", (1, 2, 3, 4, 6)), pick("z", (8, 7, 6, 5, 3))
A2, C2 = pick("v", (1, 2, 3, 8)), pick("v", (4, 5, 6, 7))
run("Witness 13b (|S| = 1)", K1, K2, A1, C1, A2, C2,
    {"s1": (set(K1) - pick("z", (3,))) | set(K2)},
    [("x", "y")])
