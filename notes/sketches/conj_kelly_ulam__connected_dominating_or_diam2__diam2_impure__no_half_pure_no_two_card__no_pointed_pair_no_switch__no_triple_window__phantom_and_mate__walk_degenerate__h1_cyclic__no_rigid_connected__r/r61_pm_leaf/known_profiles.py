#!/usr/bin/env python3
"""Round 61: where do the two known D2 & H1 & notWD profiles (W2, W6) sit relative to the stage-1 regime,
and do the degree-coloured closed-walk ties (conclusion of deg_ind_tie) separate their tied non-cut Q?
Scripts only; nothing here is a result.  Usage: python3 known_profiles.py  (from this directory)."""
import os, sys, io, contextlib, runpy, itertools
import numpy as np, networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pmlib import Prof, cw_diag, card_frac_separated


def report(name, P, Qs, Lcap=4):
    n = P.n
    print(f"== {name}: n={n} p={P.p} fixed={len(P.fixed)} orbits={P.orbits} rankW={P.rankW} H1={P.H1}")
    print(f"   metric (conn G, conn Gc, diam G, diam Gc) = {P.metric()}")
    print(f"   D={P.D} degrees={P.degvals}  r={P.r} (Krylov dim {P.kry})  M=max(r,D)={P.M}  k=n-M={n-P.M}")
    reg = 1 + 3 * P.D + P.r <= n and 1 + 4 * P.D <= n
    Lmax = (n - 1 - P.M) // P.D
    print(f"   stage-1 regime 1+3D+max(r,D)<=n: {1+3*P.D+P.M} <= {n}: {reg};  deg_ind_tie word length cap L <= {Lmax}")
    print(f"   pinned (generator-word) cap: (L+1)*M+1<=n  ->  L <= {(n-1)//P.M - 1}")
    print(f"   |E(MG)|={len(P.medges)}, cycle basis lengths {sorted(len(c) for c in nx.cycle_basis(P.MG))}")
    for Q in Qs:
        K = P.twist(Q)
        print(f"   Q={sorted(Q)}: cut={P.is_cut(Q)} odd girth={P.odd_girth(Q)} first diag-tie failure k={P.diag_tie(Q)}"
              f" cards CR-separated={len(card_frac_separated(P, Q))}/{n}")
        for L in range(1, Lcap + 1):
            bad = 0; tot = 0
            for word in itertools.product(range(P.D), repeat=L):
                cols = [P.inds[a] for a in word]
                tot += 1
                if cw_diag(K, cols) != cw_diag(P.A, cols):
                    bad += 1
            tag = "in deg_ind_tie range" if L <= Lmax else "outside range"
            print(f"      degree-indicator words of length {L} ({tag}): {bad} of {tot} words separate TW from G index-wise")


def w6():
    with contextlib.redirect_stdout(io.StringIO()):
        g = runpy.run_path(os.path.join(HERE, "..", "r57", "cardsign", "witness_w6.py"))
    n, tau, E = g["n"], g["tau"], g["E"]
    A = [[int(frozenset((a, b)) in E) for b in range(n)] for a in range(n)]
    return Prof(n, A, tau)


def w2():
    G = nx.from_graph6_bytes(b"R?Ku]YiTTIJOe[XkQuBR_ooB?~@eEO")
    n = 19
    tau = [x ^ 1 if x < 16 else x for x in range(n)]
    return Prof(n, nx.to_numpy_array(G, nodelist=range(n), dtype=int).tolist(), tau)


if __name__ == "__main__":
    report("W2", w2(), [[(2, 10), (2, 12), (4, 10), (4, 12)], [(2, 10), (2, 12), (4, 12), (4, 14), (6, 10), (6, 14)]], Lcap=3)
    report("W6", w6(), [[(13, 22), (13, 24), (15, 22), (15, 24), (17, 26), (24, 26), (26, 28)]], Lcap=3)
