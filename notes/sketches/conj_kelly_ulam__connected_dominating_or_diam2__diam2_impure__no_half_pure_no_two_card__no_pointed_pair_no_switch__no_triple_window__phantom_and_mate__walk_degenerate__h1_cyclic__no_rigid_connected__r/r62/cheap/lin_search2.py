#!/usr/bin/env python3
"""Round 62, line CHEAP: construction of ONE leaf-clause graph of threshold type (slow growth of the rooted-count
span).  Script only; random construction search stopped at the first hits, not an enumeration.
Base: lin_search.build(m, c=1, dbl) (two-sided threshold structure, four doubled positions whose consecutive
blocks are perfect matchings).  Added: h hub vertices (fixed by tau) whose neighbourhoods are unions of a prefix
and a suffix of the positions on each side (this keeps the piecewise-polynomial structure)."""
import sys, random, itertools
import numpy as np, networkx as nx
from cheap_lib import Prof, span_profile
from lin_search import build


def with_hubs(m, c, dbl, hubs):
    n0, A0, tau0 = build(m, c, dbl)
    p = len(dbl)
    # recover (side,pos) of each vertex in build's order
    lab = []
    for i in dbl:
        lab += [(0, i), (0, i)]
    lab += [(0, i) for i in range(1, m + 1) if i not in dbl] + [(1, j) for j in range(1, m + 1)]
    n = n0 + len(hubs)
    A = np.zeros((n, n), dtype=int); A[:n0, :n0] = A0
    for h, (a1, a2, b1, b2, hh) in enumerate(hubs):
        x = n0 + h
        for v, (s, i) in enumerate(lab):
            e = int(i <= a1 or i > a2) if s == 0 else int(i <= b1 or i > b2)
            A[x, v] = A[v, x] = e
        for h2 in range(h):
            A[x, n0 + h2] = A[n0 + h2, x] = (hh >> h2) & 1
    tau = tau0 + list(range(n0, n))
    return n, A, tau


if __name__ == "__main__":
    m, nh, seed0, tries = (int(a) for a in sys.argv[1:5])
    hits = 0
    for seed in range(seed0, seed0 + tries):
        rng = random.Random(seed)
        dbl = tuple(rng.sample(range(2, m), 4))
        hubs = []
        for h in range(nh):
            a1 = rng.randint(0, m); a2 = rng.randint(a1, m); b1 = rng.randint(0, m); b2 = rng.randint(b1, m)
            hubs.append((a1, a2, b1, b2, rng.randrange(1 << h) if h else 0))
        n, A, tau = with_hubs(m, 1, dbl, hubs)
        try:
            P = Prof(n, A.tolist(), tau)
        except AssertionError:
            continue
        if not P.H1 or P.metric() != (True, True, 2, 2) or nx.is_forest(P.MG):
            continue
        ranks, _ = span_profile(P, 5)
        print(f"seed={seed} m={m} dbl={dbl} hubs={hubs} n={n} p={P.p} orbits={P.orbits} D={P.D} r={P.r} ranks<=5 {ranks}", flush=True)
        hits += 1
        if hits >= 4:
            break
