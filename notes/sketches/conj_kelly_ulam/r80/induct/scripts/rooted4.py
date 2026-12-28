#!/usr/bin/env python3
"""r80 INDUCT, task 2 calibration (tests a candidate lemma, not the conjecture).

Candidate lemma L_k: "the rooted induced counts s((A, a), (G, z)) for |A| = k are a function of
the deck of G and the card G - z".  If L_k holds, any two vertices u, v of one graph with
G - u isomorphic to G - v have equal rooted k-counts.  So a graph with removal-similar u, v and
different rooted k-counts refutes L_k.  (k <= 3 is a paper derivation: degree, neighbour degree
sum, triangles through z.)  Exhaustive over connected graphs of order n (networkx atlas, n <= 7).
"""
import sys, itertools
from collections import Counter
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

def canon_rooted(H, r):
    # canonical form of a rooted graph on <= 5 vertices by brute force
    vs = [v for v in H if v != r]
    best = None
    for p in itertools.permutations(vs):
        order = [r] + list(p)
        code = tuple(int(H.has_edge(order[i], order[j])) for i in range(len(order)) for j in range(i))
        if best is None or code < best: best = code
    return best

def rooted_counts(G, z, k):
    c = Counter()
    others = [v for v in G if v != z]
    for S in itertools.combinations(others, k - 1):
        c[canon_rooted(G.subgraph((z,) + S), z)] += 1
    return c

def main(nmax, k):
    hits = 0; pairs = 0
    for G in graph_atlas_g():
        n = G.number_of_nodes()
        if n < k + 1 or n > nmax or not nx.is_connected(G): continue
        V = list(G)
        cards = {v: G.subgraph([w for w in V if w != v]) for v in V}
        inv = {v: (tuple(sorted(d for _, d in cards[v].degree())), nx.weisfeiler_lehman_graph_hash(cards[v])) for v in V}
        for u, v in itertools.combinations(V, 2):
            if inv[u] != inv[v] or not nx.is_isomorphic(cards[u], cards[v]): continue
            pairs += 1
            cu, cv = rooted_counts(G, u, k), rooted_counts(G, v, k)
            if cu != cv:
                hits += 1
                if hits <= 3:
                    print(f"  n={n} edges={sorted(G.edges())} u={u} v={v}")
                    print(f"    counts differ at {[(t, cu[t], cv[t]) for t in set(cu) | set(cv) if cu[t] != cv[t]]}")
    print(f"k={k} nmax={nmax}: removal-similar pairs={pairs}, pairs with different rooted {k}-counts={hits}")

if __name__ == '__main__':
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    for k in (3, 4, 5):
        main(nmax, k)
