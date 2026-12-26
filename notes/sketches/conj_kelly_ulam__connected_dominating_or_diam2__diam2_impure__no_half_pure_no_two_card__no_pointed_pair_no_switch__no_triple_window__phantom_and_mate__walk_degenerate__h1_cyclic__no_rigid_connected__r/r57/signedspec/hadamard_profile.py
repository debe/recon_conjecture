#!/usr/bin/env python3
"""Round 57 signedspec: ONE explicit decorated Hadamard-K_{4,4} profile inside the metric clauses.
M_tau = K_{4,4} (rows 0..3, columns 4..7), signature = a 4x4 Hadamard matrix, Q = the 4 edges where the
signature differs from the one with rows 1,2 exchanged (t4 section 6.4).  Decoration: seeded draw; the
script scans seeds ONLY to find a decoration with H1 and both diameters <= 2 (a witness design step, not a
search for a counterexample), then reports card invariants for that single graph."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from profile_lib import *

H = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]
NP = 8
medges = {(r, 4 + c): H[r][c] for r in range(4) for c in range(4)}
Q = [(1, 5), (1, 6), (2, 5), (2, 6)]

def find(nfix, pblock, pfix, maxseed=4000):
    for seed in range(maxseed):
        n, adj = build(NP, medges, seed, nfix, pblock, pfix)
        if diam(adj) is None or diam(adj) > 2: continue
        dc = diam(comp(adj))
        if dc is None or dc > 2: continue
        if h1_rank(adj) != NP + nfix: continue
        return seed, n, adj
    return None

def main():
    nfix, pblock, pfix = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3])
    got = find(nfix, pblock, pfix)
    if got is None: print("no decoration found in the seed range"); return
    seed, n, adj = got
    print(f"decoration: nfix={nfix} pblock={pblock} pfix={pfix} seed={seed}; n={n}")
    assert is_aut_tau(adj, NP)
    assert matching_graph(adj, NP) == set(medges)
    K = twist(adj, NP, Q)
    print("graph6 G:", nx.to_graph6_bytes(to_nx(adj), nodes=range(n), header=False).decode().strip())
    print("graph6 K:", nx.to_graph6_bytes(to_nx(K), nodes=range(n), header=False).decode().strip())
    print("metric: diam G =", diam(adj), " diam G^c =", diam(comp(adj)), "; diam K =", diam(K), " diam K^c =", diam(comp(K)))
    print("H1: rank =", h1_rank(adj), " orbits =", NP + nfix, "; H1 for K: rank =", h1_rank(K))
    B, BQ = Bmat(adj, NP), Bmat(K, NP)
    print("Q is a cut of M:", is_cut(NP, set(medges), Q), "; diagonal tie (k <= 4*NP):", diag_tie(B, BQ, 4 * NP))
    print("G ~ K:", nx.is_isomorphic(to_nx(adj), to_nx(K)))
    res = compare_cards(adj, K)
    fixed = list(range(2 * NP, n))
    print(f"cards with equal walk-label multisets: {len(res['walk'])} of {n}")
    print(f"cards with equal 1-WL histograms: {len(res['wl1'])} of {n}: {res['wl1']} (fixed points are {fixed});"
          f" first separating rounds: {sorted(Counter(res['wl1round'].values()).items())}")
    print(f"cards with equal 2-WL histograms: {len(res['wl2'])} of {n}: {res['wl2']}")
    print(f"isomorphic cards: {len(res['iso'])} of {n}: {res['iso']}")

main()
