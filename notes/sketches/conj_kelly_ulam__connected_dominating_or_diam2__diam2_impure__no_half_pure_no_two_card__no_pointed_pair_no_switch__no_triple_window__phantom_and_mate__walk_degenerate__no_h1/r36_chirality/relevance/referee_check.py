"""Referee control for r36 line "relevance", Witnesses 13a and 13b.

Evidence only. Two hand-built graphs, rebuilt independently from the notebook's prose
(not imported from check_pinned_witness.py). No enumeration, no sampling.

Checks:
  1. conjuncts 1-3 of the leaf (connected, complement connected, both diameters <= 2);
  2. G^hs not isomorphic to G, with the repository's exact canonical form;
  3. the leaf's negated clause N2 (unique_copy_gluing) evaluated literally on the graph:
     exists ordered (u, v), u != v, such that
       (a) no other unordered pair {p, q} has G - {p, q} isomorphic to G - {u, v}
           (a T with induce T iso G - {u, v} has n - 2 vertices, so T = {p, q}^c), and
       (b) for every g in Aut(G - {u, v}) there is h in Aut(G - {u, v}) with
           h(N(v)) = N(v) and (g o h)(N(u)) = N(u) (neighbourhoods inside V - {u, v}).
     If N2 holds the graph is NOT in the leaf (the leaf negates N2);
  4. N1 (pure degree class) literally;
  5. N11 (walk rank): rank of the integer orthogonal complement of the walk vectors and the
     degree-class indicators; the leaf needs rank >= 2.
"""
import sys
from itertools import combinations
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
import sympy

sys.path.insert(0, "/home/db/repositories/recon_conjecture/tools/search")
from small_graphs import canon  # noqa: E402


def witness(A1, C1, A2, C2, pins, xedges):
    G = nx.Graph()
    K1 = [("z", i) for i in range(1, 9)]
    K2 = [("v", i) for i in range(1, 9)]
    G.add_nodes_from(K1 + K2 + ["x", "y"] + list(pins))
    G.add_edges_from(zip(K1, K1[1:]))
    G.add_edges_from(zip(K2, K2[1:]))
    for w in A1 | A2:
        G.add_edge("x", w)
    for w in C1 | C2:
        G.add_edge("y", w)
    for s, N in pins.items():
        for w in N:
            G.add_edge(s, w)
    G.add_edges_from(xedges)
    return G


def z(*i):
    return {("z", k) for k in i}


def v(*i):
    return {("v", k) for k in i}


ZALL, VALL = z(*range(1, 9)), v(*range(1, 9))


def report(name, G, Ghs):
    print("==", name, "n =", G.number_of_nodes(), "|E| =", G.number_of_edges())
    Gc = nx.complement(G)
    print(" conjuncts 1-3:", nx.is_connected(G), nx.is_connected(Gc), nx.diameter(G), nx.diameter(Gc))
    print(" canon(G) == canon(G^hs):", canon(nx.convert_node_labels_to_integers(G))
          == canon(nx.convert_node_labels_to_integers(Ghs)))
    V = list(G)
    deg = dict(G.degree())
    # 2-deleted classes
    keys = {}
    for p, q in combinations(V, 2):
        H = nx.convert_node_labels_to_integers(G.subgraph([w for w in V if w not in (p, q)]))
        keys[frozenset((p, q))] = canon(H)
    from collections import Counter
    cnt = Counter(keys.values())
    # N2
    n2 = []
    for u in V:
        for w in V:
            if u == w or cnt[keys[frozenset((u, w))]] != 1:
                continue
            H = G.subgraph([t for t in V if t not in (u, w)])
            auts = list(GraphMatcher(H, H).isomorphisms_iter())
            Nu = {t for t in H if G.has_edge(u, t)}
            Nw = {t for t in H if G.has_edge(w, t)}
            ok = all(any({h[t] for t in Nw} == Nw and {g[h[t]] for t in Nu} == Nu for h in auts) for g in auts)
            if ok:
                n2.append((u, w, len(auts)))
    print(" N2 witnesses (u, v, |Aut(G-{u,v})|), first 6:", [(str(a), str(b), k) for a, b, k in n2[:6]],
          "total", len(n2))
    # N1
    n1 = []
    for u in V:
        D = [t for t in V if deg[t] == deg[u]]
        good = True
        for xx in D:
            for yy in V:
                if yy == xx:
                    continue
                for xp in D:
                    for yp in V:
                        if yp == xp:
                            continue
                        if keys[frozenset((xx, yy))] == keys[frozenset((xp, yp))] and \
                                G.has_edge(xx, yy) != G.has_edge(xp, yp):
                            good = False
                            break
                    if not good:
                        break
                if not good:
                    break
            if not good:
                break
        if good:
            n1.append(str(u))
    print(" N1 holds at u in:", n1)
    # N11
    A = sympy.Matrix(nx.to_numpy_array(G, nodelist=V).astype(int).tolist())
    rows = []
    w = sympy.Matrix([1] * len(V))
    for _ in range(len(V) + 1):
        rows.append(list(w))
        w = A * w
    for d in sorted(set(deg.values())):
        rows.append([1 if deg[t] == d else 0 for t in V])
    r = sympy.Matrix(rows).rank()
    print(" N11: rank(walk + degree indicators) =", r, " orthogonal complement rank =", len(V) - r)


# Witness 13a
pins = {"s1": (ZALL - z(1, 4)) | VALL, "s2": ZALL | (VALL - v(1, 4, 6))}
xe = [("x", "y"), ("s1", "x"), ("s1", "y")]
G = witness(z(1, 4, 6), z(8, 5, 3), v(1, 4, 6), v(8, 5, 3), pins, xe)
Ghs = witness(z(1, 4, 6), z(8, 5, 3), v(8, 5, 3), v(1, 4, 6), pins, xe)
report("Witness 13a", G, Ghs)

# Witness 13b
pins = {"s": (ZALL - z(3)) | VALL}
xe = [("x", "y")]
G = witness(z(1, 2, 3, 4, 6), z(8, 7, 6, 5, 3), v(1, 2, 3, 8), v(4, 5, 6, 7), pins, xe)
Ghs = witness(z(1, 2, 3, 4, 6), z(8, 7, 6, 5, 3), v(4, 5, 6, 7), v(1, 2, 3, 8), pins, xe)
report("Witness 13b", G, Ghs)
