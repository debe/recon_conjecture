#!/usr/bin/env python3
"""Round 68, line FIXED: construct ONE graph F12 (n = 25) in FixedCRClass on which BOTH checked neighbours fail:
the `__q` hypothesis (at the only fixed vertex) and WDCond.  Seeded search, first hit printed, no enumeration.

Design.  tau swaps 2i <-> 2i+1 for i < 12 and fixes x = 24.
  Part 1 (reps 0..14): the signed K_{4,4} of W7 (round 61; Hadamard signs) between the sides X = {0,2,4,6} and
     Y = {8,10,12,14}.  Its non-cut edge set Q0 = {(2,10),(2,12),(4,10),(4,12)} has the full signed diagonal tie.
  Part 2 (reps U = 16, V = 18, C = 20, D = 22): matching blocks U-C +, U-D +, C-D +, V-C +, V-D -.  So the triangle
     U-C-D of MG is positive and V-C-D is negative.
  Every other block is homogeneous (empty or full), random, subject to: U and V have the same unsigned type to
  every other orbit and the same inner bit.  So the transposition e = (U V) of orbits is an automorphism of the
  unsigned quotient of G - x.  x is adjacent to the pair U, not to the pair V; other attachments random.
The signed matrix is B1 (+) B2, so Q0 keeps its diagonal tie: WDCond fails.
MG has two components, so the partial swaps on one component are further automorphisms (|Aut G| = 4 is
expected and reported); tau is still the only involution with H1, because an H1 involution has the classes of the
walk/degree generators as its orbits.
Accepted only if: tau involutive automorphism; H1 (exact nullspace form); diam G = diam Gc = 2;
`__q` hypothesis False at x; plain-CR recognition False at x; FixedCRRecog True at x; Q0 inside E(MG), not a cut,
with the full diagonal tie.  WF status of Q0 is reported.
Usage: python3 build_f12.py [seed] [tries]"""
import os, sys, random, itertools
import numpy as np, networkx as nx
from sympy import Matrix
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pmlib import Prof, card_frac_separated
from calib_fixed import quotient_rigid
from build_f9 import recog

N = 25; X = 24
W7 = nx.from_graph6_bytes(b"S?~uEAiTTIJOe[XkQvzR}KNor{M]W@e]C")
A7 = nx.to_numpy_array(W7, nodelist=range(20), dtype=int)
SX = [0, 2, 4, 6]; SY = [8, 10, 12, 14]
U, V, C, D = 16, 18, 20, 22
Q0 = [(2, 10), (2, 12), (4, 10), (4, 12)]


def block(A, a, b, kind):
    a2, b2 = a + 1, b + 1
    prs = {"F": [(a, b), (a, b2), (a2, b), (a2, b2)], "+": [(a, b), (a2, b2)], "-": [(a, b2), (a2, b)], "0": []}[kind]
    for u, v in prs:
        A[u, v] = A[v, u] = 1


def candidate(rnd):
    A = np.zeros((N, N), dtype=int)
    for a in SX:
        for b in SY:
            for u in (a, a + 1):
                for v in (b, b + 1):
                    A[u, v] = A[v, u] = A7[u, v]
    for S in (SX, SY):
        for a, b in itertools.combinations(S, 2):
            block(A, a, b, rnd.choice("0F"))
    for a, b, k in ((U, C, "+"), (U, D, "+"), (C, D, "+"), (V, C, "+"), (V, D, "-")):
        block(A, a, b, k)
    block(A, U, V, rnd.choice("0F"))
    for p in SX + SY:
        k = rnd.choice("0F"); block(A, p, U, k); block(A, p, V, k)
        block(A, p, C, rnd.choice("0F")); block(A, p, D, rnd.choice("0F"))
    inner = {p: rnd.randint(0, 1) for p in SX + SY + [U, C, D]}
    inner[V] = inner[U]
    for p, b in inner.items():
        A[p, p + 1] = A[p + 1, p] = b
    nb = [U] + [p for p in SX + SY + [C, D] if rnd.randint(0, 1)]
    for p in nb:
        for u in (p, p + 1):
            A[u, X] = A[X, u] = 1
    return A


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    tries = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    rnd = random.Random(seed)
    tau = [v ^ 1 if v < 24 else v for v in range(N)]
    stats = {"h1": 0, "metric": 0, "recog": 0, "aut": 0}
    for attempt in range(tries):
        A = candidate(rnd)
        P = Prof(N, A.tolist(), tau)
        if not P.H1:
            continue
        stats["h1"] += 1
        if P.metric() != (True, True, 2, 2):
            continue
        stats["metric"] += 1
        r = recog(A, tau, X)
        if not r["seededCR"][1]:
            continue
        stats["recog"] += 1
        G = P.graph()
        auts = sum(1 for _ in nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
        stats["aut"] += 1
        break
    else:
        print("no hit", stats); sys.exit(1)
    print("seed", seed, "attempt", attempt, "filter counts", stats)
    print("graph6", nx.to_graph6_bytes(G, header=False).decode().strip())
    rows = [list(map(int, w)) for w in P.wv] + [list(map(int, x)) for x in P.inds]
    ns = Matrix(rows).nullspace()
    h1 = all(all(v[tau[x]] == -v[x] for x in range(N)) for v in ns)
    print("(1) tau = swap 2i <-> 2i+1 (i < 12), fixes 24: involutive automorphism ok; |Aut G| =", auts)
    print("(2) H1 part 3 (exact nullspace, dim", len(ns), "):", h1, "; rank W =", P.rankW, "= orbits", P.orbits,
          "; degrees", P.degvals)
    assert h1
    print("(3) (conn G, conn Gc, diam G, diam Gc) =", P.metric())
    print("(4) MG edges", len(P.medges), "; cyclic:", not nx.is_forest(P.MG), "; connected:", nx.is_connected(P.MG),
          "; components", sorted(sorted(c) for c in nx.connected_components(P.MG)))
    cnt, nontriv = quotient_rigid(N, A.tolist(), tau, X)
    print("(5) quotient automorphisms of G - x:", cnt, "=> `__q` hypothesis at the only fixed vertex:", cnt == 1,
          "; a non-trivial one moves", nontriv)
    for lab in ("walk0", "seededCR", "plainCR"):
        k, ok, cl = r[lab]
        mixed = [sorted(c) for c in cl if 0 < len({v for v in c if A[X][v]}) < len(c)]
        print(f"(6) {lab}: classes on G - x = {k} (orbits of G - x: 12); N(x) union of classes: {ok}; mixed classes: {mixed}")
    print("    N(x) =", sorted(v for v in range(N) if A[X][v]))
    inMG = all(P.MG.has_edge(*e) for e in Q0)
    tie = P.diag_tie(Q0, 2 * N + 2)
    K = nx.from_numpy_array(np.array(P.twist(Q0), dtype=int))
    sep = card_frac_separated(P, Q0)
    print(f"(7) Q0 = {Q0}: inside E(MG) {inMG}; cut {P.is_cut(Q0)}; first k <= 2n+2 with diag((B^Q0)^k) != diag(B^k): {tie}"
          f" (None = tie) => WDCond {'FAILS' if (tie is None and not P.is_cut(Q0)) else 'not refuted by Q0'} for tau")
    print(f"    TW(Q0) isomorphic to G: {nx.is_isomorphic(G, K)}; same-index cards NOT fractionally isomorphic: "
          f"{len(sep)} of {N} (WF hypothesis for Q0: {len(sep) == 0})")
    print("edge list:", sorted(tuple(sorted(e)) for e in G.edges()))


if __name__ == "__main__":
    main()
