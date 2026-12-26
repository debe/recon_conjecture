#!/usr/bin/env python3
"""Round 61: s' for W7 (least s such that rooted hom-count vectors of connected patterns on <= s vertices span
the tau-invariant vectors), i.e. where the (uncompiled) stage 2 of the pairing method would stand on W7.
Script only.  Rooted counts by brute force for s <= 4; s = 5 by tensor contraction (numpy einsum)."""
import os, sys, itertools
import numpy as np, networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from pmlib import Prof, rank_q
G = nx.from_graph6_bytes(b"S?~uEAiTTIJOe[XkQvzR}KNor{M]W@e]C"); n = 20
tau = [x ^ 1 if x < 16 else x for x in range(n)]
A = nx.to_numpy_array(G, nodelist=range(n), dtype=np.int64)
P = Prof(n, A.tolist(), tau)
letters = "abcde"


def rooted(F, root):
    nodes = sorted(F.nodes()); idx = {v: letters[i] for i, v in enumerate(nodes)}
    if F.number_of_edges() == 0:
        return np.ones(n, dtype=np.int64)
    spec = ",".join(idx[a] + idx[b] for a, b in F.edges()) + "->" + idx[root]
    return np.einsum(spec, *([A] * F.number_of_edges()), optimize=True)


vecs = []
atlas = [F for F in nx.graph_atlas_g() if F.number_of_nodes() >= 1 and nx.is_connected(F)]
for s in range(1, 6):
    for F in atlas:
        if F.number_of_nodes() == s:
            for root in F.nodes():
                vecs.append([int(x) for x in rooted(F, root)])
    rk = rank_q(vecs)
    print(f"connected rooted patterns on <= {s} vertices: span rank {rk} (target orbits = {P.orbits})")
    if rk == P.orbits:
        print("s' =", s, "; stage-2 range for a pinned L-cycle: L * s' <= n - 1 = 19  ->  L <=", 19 // s,
              "; s' + M <= n:", s + P.M <= n)
        break
