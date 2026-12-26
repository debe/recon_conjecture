#!/usr/bin/env python3
"""Round 57 signedspec: on the ONE witness W2 (and the calibration graph W0 is not re-run here),
count the stable colour-refinement classes of each card of G.  If the stable colouring of a card
is discrete, fractional isomorphism of that card with any graph is the same as isomorphism
(standard fact, paper level), so at such a card the candidate condition FC has exactly the
strength of card alignment."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from profile_lib import *
H = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]
NP = 8
medges = {(r, 4 + c): H[r][c] for r in range(4) for c in range(4)}
n, adj = build(NP, medges, 0, 3, 0.5, 0.5)
def stable_classes(M):
    m = len(M); col = [0] * m
    while True:
        sig = [(col[a], tuple(sorted(col[b] for b in range(m) if M[a][b]))) for a in range(m)]
        ids = {s: t for t, s in enumerate(sorted(set(sig)))}
        new = [ids[s] for s in sig]
        if len(set(new)) == len(set(col)): return len(set(new))
        col = new
print("stable colour classes of G itself:", stable_classes(adj), "of", n, "(orbits of tau: 11)")
res = {v: stable_classes(card(adj, v)) for v in range(n)}
print("stable colour classes per card (card order n - 1 = %d):" % (n - 1), res)
print("cards with discrete stable colouring:", [v for v in res if res[v] == n - 1])
