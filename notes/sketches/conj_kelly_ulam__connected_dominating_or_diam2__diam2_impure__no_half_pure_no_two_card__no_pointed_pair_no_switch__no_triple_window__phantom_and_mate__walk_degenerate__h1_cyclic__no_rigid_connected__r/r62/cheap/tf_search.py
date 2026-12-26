#!/usr/bin/env python3
"""Round 62, line CHEAP: construction of ONE triangle-free tau-invariant graph for the witness of large s'
(not an enumeration: random greedy maximal triangle-free graphs, stopped at the first hit).
A triangle-free graph has at most 9 nonzero rooted-count vectors of connected patterns on <= 4 vertices
(the rooted trees and C4), so s' >= 5 as soon as it has more than 9 tau-orbits.
Usage: python3 tf_search.py [n p seed0 tries]"""
import sys, random, itertools
import numpy as np, networkx as nx
from cheap_lib import Prof


def build(n, p, rng):
    tau = [x ^ 1 if x < 2 * p else x for x in range(n)]
    orbs = {}
    for x, y in itertools.combinations(range(n), 2):
        o = frozenset({frozenset((x, y)), frozenset((tau[x], tau[y]))})
        orbs[o] = 1
    orbs = list(orbs); rng.shuffle(orbs)
    A = np.zeros((n, n), dtype=int)
    for o in orbs:
        es = [tuple(e) for e in o]
        B = A.copy()
        for x, y in es:
            B[x, y] = B[y, x] = 1
        if all(not (B[x] & B[y]).any() for x, y in es):
            A = B
    return A, tau


def good(A, tau, n):
    P = Prof(n, A.tolist(), tau)
    if not P.H1:
        return None
    if P.metric() != (True, True, 2, 2):
        return None
    # a 4-cycle of the matching graph (the pattern the length-3 words pin)
    M = P.MG
    if not any(len(set(M[a]) & set(M[b])) >= 2 for a, b in itertools.combinations(M.nodes(), 2)):
        return None
    return P


if __name__ == "__main__":
    n, p, seed0, tries = (int(a) for a in (sys.argv[1:5] if len(sys.argv) >= 5 else (20, 6, 0, 20000)))
    for seed in range(seed0, seed0 + tries):
        rng = random.Random(seed)
        A, tau = build(n, p, rng)
        P = good(A, tau, n)
        if P is None:
            continue
        G = nx.from_numpy_array(A)
        cb = sorted(len(c) for c in nx.cycle_basis(P.MG))
        print("seed", seed, "graph6", nx.to_graph6_bytes(G, header=False).decode().strip(), "edges", G.number_of_edges(),
              "D", P.D, "r", P.r, "MG edges", len(P.medges), "cycle basis", cb, flush=True)
        if len(sys.argv) < 6:
            break
