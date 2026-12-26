#!/usr/bin/env python3
"""Round 62, line CHEAP: rank growth of the rooted-count span on structured graphs (mechanism test for
'large s''; NOT leaf members, no leaf clause is claimed).  Script only.
Threshold graph T_m: vertices 1..m, i ~ j iff i + j > m.  Two-sided variant X_{a,b}: thresholds inside the two
sides, anti-threshold across.  The rooted count of a pattern on s vertices at vertex i is piecewise polynomial of
degree < s in i, so the span over patterns on <= s vertices has dimension O(s) (sketch); the script reports the
exact ranks for s <= 5 against the number of distinct vertex classes (distinct rows up to twins)."""
import numpy as np, networkx as nx
from cheap_lib import ATLAS, rooted, root_classes, rank_q


def ranks(A, smax=5):
    vecs = []; out = []
    for s in range(1, smax + 1):
        for F in ATLAS:
            if F.number_of_nodes() == s:
                for root in root_classes(F):
                    vecs.append([int(x) for x in rooted(A, F, root)])
        out.append(rank_q(vecs))
    return out


def cr_classes(A):
    n = len(A); col = [0] * n
    while True:
        sig = [(col[u], tuple(sorted(col[w] for w in range(n) if A[u, w]))) for u in range(n)]
        keys = {s: i for i, s in enumerate(sorted(set(sig)))}
        new = [keys[s] for s in sig]
        if len(set(new)) == len(set(col)):
            return len(set(new))
        col = new


for m in (16, 24, 32):
    A = np.array([[int(i != j and i + j > m) for j in range(1, m + 1)] for i in range(1, m + 1)], dtype=np.int64)
    print(f"threshold T_{m}: colour-refinement classes {cr_classes(A)}, ranks of the span by pattern size {ranks(A)}")
for a, b in ((8, 12), (12, 18)):
    n = a + b
    def adj(x, y):
        if x == y:
            return 0
        sx, ix = (0, x + 1) if x < a else (1, x - a + 1)
        sy, iy = (0, y + 1) if y < a else (1, y - a + 1)
        if sx == sy:
            return int(ix + iy > (a if sx == 0 else b))
        iu, iv = (ix, iy) if sx == 0 else (iy, ix)
        return int(iu * b + iv * a <= a * b)
    A = np.array([[adj(x, y) for y in range(n)] for x in range(n)], dtype=np.int64)
    G = nx.from_numpy_array(A); Gc = nx.complement(G)
    met = (nx.is_connected(G), nx.is_connected(Gc), nx.diameter(G) if nx.is_connected(G) else None,
           nx.diameter(Gc) if nx.is_connected(Gc) else None)
    print(f"two-sided X_({a},{b}): n={n} metric {met}, colour-refinement classes {cr_classes(A)}, ranks {ranks(A)}")
