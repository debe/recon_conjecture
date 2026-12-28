#!/usr/bin/env python3
"""r80 INDUCT, task 2 calibration, part 2: pseudo-similar pairs.

The atlas run (rooted4.py, n <= 7) is vacuous for the question: graphs of order <= 7 have no
pseudo-similar vertices (Harary-Palmer; UNVERIFIED citation), so every removal-similar pair there
is similar.  Here: the standard construction.  X has a semiregular automorphism rho of order 3;
G = X - a; then u = rho(a), v = rho^2(a) satisfy G - u isomorphic to G - v (by rho^2).
Compare the rooted induced k-counts of G at u and v.  A difference refutes the candidate lemma
L_k ("rooted k-counts at z are a function of the deck and the card at z").
"""
import sys, random, itertools
from collections import Counter
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher, categorical_node_match
from rooted4 import rooted_counts

def sym_graph(m, p, rng):
    # vertices (i, b), i in Z_3, b in range(m); rho: i -> i + 1
    X = nx.Graph(); X.add_nodes_from((i, b) for i in range(3) for b in range(m))
    for b in range(m):
        if rng.random() < p:
            X.add_edges_from((((i, b), ((i + 1) % 3, b)) for i in range(3)))
    for b in range(m):
        for c in range(b + 1, m):
            for s in range(3):
                if rng.random() < p:
                    X.add_edges_from((((i, b), ((i + s) % 3, c)) for i in range(3)))
    return X

def unrooted(G, z, k):
    c = Counter()
    for S in itertools.combinations([w for w in G if w != z], k - 1):
        H = G.subgraph((z,) + S)
        c[min(tuple(int(H.has_edge(p[i], p[j])) for i in range(k) for j in range(i))
              for p in itertools.permutations(H.nodes))] += 1
    return c

def similar(G, u, v):
    A = G.copy(); B = G.copy()
    nx.set_node_attributes(A, {w: int(w == u) for w in A}, 'r')
    nx.set_node_attributes(B, {w: int(w == v) for w in B}, 'r')
    return GraphMatcher(A, B, node_match=categorical_node_match('r', 0)).is_isomorphic()

def main(m, trials, seed):
    rng = random.Random(seed)
    stats = Counter()
    shown = 0
    for _ in range(trials):
        X = sym_graph(m, 0.5, rng)
        a, u, v = (0, 0), (1, 0), (2, 0)
        G = X.copy(); G.remove_node(a)
        assert nx.is_isomorphic(G.subgraph([w for w in G if w != u]), G.subgraph([w for w in G if w != v]))
        if similar(G, u, v):
            stats['similar'] += 1; continue
        stats['pseudo-similar'] += 1
        for k in (3, 4, 5):
            cu, cv = rooted_counts(G, u, k), rooted_counts(G, v, k)
            # sanity: the unrooted counts through u and v agree (Kelly), type by type
            assert unrooted(G, u, k) == unrooted(G, v, k)
            if cu != cv:
                stats[f'differ at k={k}'] += 1
                if k == 4 and shown < 2:
                    shown += 1
                    print(f"  example order {G.number_of_nodes()}: edges={sorted(G.edges())}")
                    print(f"    u={u} v={v} differing rooted 4-types (code, at u, at v): "
                          f"{[(t, cu[t], cv[t]) for t in set(cu) | set(cv) if cu[t] != cv[t]]}")
    print(f"m={m} order of G={3 * m - 1} trials={trials} seed={seed}: {dict(stats)} (unrooted sanity passed)")

if __name__ == '__main__':
    for m in (3, 4):
        main(m, int(sys.argv[1]) if len(sys.argv) > 1 else 300, 80)
