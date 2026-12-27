#!/usr/bin/env python3
"""Round 68, line FIXED: construct ONE graph F9 separating the class FixedCRClass from the class of the checked
`__q` step (seeded search; the first hit is printed; no enumeration table).

Design (n = 17): eight tau-pairs {2i, 2i+1} and one tau-fixed vertex x = 16.  The unsigned quotient of G - x has
the transposition e of the pair-orbits 6 and 7 as an automorphism (equal unsigned block types to every other
orbit, equal inner bits), so the card at x is NOT quotient-rigid: the hypothesis of `__q` fails at the only fixed
vertex.  x is adjacent to orbit 6 and not to orbit 7; the signs of the matching blocks are random, so the signed
closed-walk counts may tell orbit 6 from orbit 7.
Accepted only if: tau involutive automorphism, H1 (exact nullspace form of the Lean clause), diam G = diam Gc = 2,
matching graph cyclic, |Aut G| = 2 (so tau is the only involutive automorphism), `__q` hypothesis False at x,
plain-CR recognition False at x, FixedCRRecog True at x.
Then WD status (all classes of E(MG) modulo cuts) and WF status (cards of diagonal-tied twists) are reported.
Usage: python3 build_f9.py [seed] [want_wd_fail 0/1] [tries]"""
import os, sys, random, itertools
import numpy as np, networkx as nx
from sympy import Matrix
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pmlib import Prof, card_frac_separated
from calib_fixed import seeds, refine, classes, quotient_rigid

N = 17; X = 16; NP = 8


def candidate(rnd):
    A = np.zeros((N, N), dtype=int)
    T = [[None] * NP for _ in range(NP)]
    inner = [rnd.randint(0, 1) for _ in range(NP)]
    inner[7] = inner[6]
    for i, j in itertools.combinations(range(NP), 2):
        T[i][j] = T[j][i] = rnd.choice("0MMF")
    for j in range(6):
        T[7][j] = T[j][7] = T[6][j]
    for i in range(NP):
        if inner[i]:
            A[2 * i, 2 * i + 1] = A[2 * i + 1, 2 * i] = 1
    for i, j in itertools.combinations(range(NP), 2):
        a, a2, b, b2 = 2 * i, 2 * i + 1, 2 * j, 2 * j + 1
        if T[i][j] == "F":
            prs = [(a, b), (a, b2), (a2, b), (a2, b2)]
        elif T[i][j] == "M":
            prs = [(a, b), (a2, b2)] if rnd.randint(0, 1) else [(a, b2), (a2, b)]
        else:
            prs = []
        for u, v in prs:
            A[u, v] = A[v, u] = 1
    nb = {6} | {i for i in range(6) if rnd.randint(0, 1)}
    for i in nb:
        for u in (2 * i, 2 * i + 1):
            A[u, X] = A[X, u] = 1
    return A


def recog(A, tau, x):
    n = len(A)
    verts = [v for v in range(n) if v != x]
    A0 = [[int(A[a][b]) for b in verts] for a in verts]
    Nx = {v for v in verts if A[x][v]}
    s = seeds(A0); names = {}
    s0 = [names.setdefault(c, len(names)) for c in s]
    cr, _ = refine(A0, s0)
    plain, _ = refine(A0, [0] * len(verts))
    out = {}
    for lab, col in (("walk0", s0), ("seededCR", cr), ("plainCR", plain)):
        cl = classes(col, verts)
        out[lab] = (len(cl), all(len(Nx & set(c)) in (0, len(c)) for c in cl), cl)
    return out


def wd_status(P):
    T = nx.minimum_spanning_tree(P.MG) if nx.is_connected(P.MG) else nx.Graph(
        [e for comp in nx.connected_components(P.MG) for e in nx.minimum_spanning_tree(P.MG.subgraph(comp)).edges()])
    co = [tuple(sorted(e)) for e in P.MG.edges() if not T.has_edge(*e)]
    tied = [list(S) for m in range(1, len(co) + 1) for S in itertools.combinations(co, m)
            if P.diag_tie(list(S), 2 * len(P.reps) + 2) is None]
    return co, tied


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    want = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    tries = int(sys.argv[3]) if len(sys.argv) > 3 else 200000
    rnd = random.Random(seed)
    tau = [v ^ 1 if v < 16 else v for v in range(N)]
    stats = {"h1": 0, "metric": 0, "cyc": 0, "aut": 0, "recog": 0}
    for attempt in range(tries):
        A = candidate(rnd)
        P = Prof(N, A.tolist(), tau)
        if not P.H1:
            continue
        stats["h1"] += 1
        if P.metric() != (True, True, 2, 2):
            continue
        stats["metric"] += 1
        if nx.is_forest(P.MG):
            continue
        stats["cyc"] += 1
        r = recog(A, tau, X)
        if not r["seededCR"][1]:
            continue
        stats["recog"] += 1
        G = P.graph()
        auts = sum(1 for _ in nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
        if auts != 2:
            continue
        stats["aut"] += 1
        co, tied = wd_status(P)
        if want and not tied:
            continue
        break
    else:
        print("no hit", stats); sys.exit(1)
    print("seed", seed, "attempt", attempt, "filter counts", stats)
    print("graph6", nx.to_graph6_bytes(G, header=False).decode().strip())
    print("edge list:", sorted(tuple(sorted(e)) for e in G.edges()))
    rows = [list(map(int, w)) for w in P.wv] + [list(map(int, x)) for x in P.inds]
    ns = Matrix(rows).nullspace()
    h1 = all(all(v[tau[x]] == -v[x] for x in range(N)) for v in ns)
    print("(1) tau = swap 2i <-> 2i+1 (i < 8), fixes 16: involutive automorphism ok; |Aut G| =", auts)
    print("(2) H1 part 3 (exact nullspace, dim", len(ns), "):", h1, "; rank W =", P.rankW, "= orbits", P.orbits,
          "; degrees", P.degvals)
    assert h1
    print("(3) (conn G, conn Gc, diam G, diam Gc) =", P.metric())
    print("(4) MG edges", sorted(P.medges), "; cyclic:", not nx.is_forest(P.MG), "; connected:", nx.is_connected(P.MG))
    cnt, nontriv = quotient_rigid(N, A.tolist(), tau, X)
    print("(5) quotient automorphisms of G - x:", cnt, "=> `__q` hypothesis at the only fixed vertex:", cnt == 1,
          "; a non-trivial one moves", nontriv)
    for lab in ("walk0", "seededCR", "plainCR"):
        k, ok, cl = r[lab]
        mixed = [sorted(c) for c in cl if 0 < len({v for v in c if A[X][v]}) < len(c)]
        print(f"(6) {lab}: classes on G - x = {k} (orbits of G - x: 8); N(x) union of classes: {ok}; mixed classes: {mixed}")
    print("    N(x) =", sorted(v for v in range(N) if A[X][v]))
    print(f"(7) WD: classes of E(MG) mod cuts = {2**len(co)-1}; non-cut classes with the full diagonal tie = {len(tied)}"
          f" => WDCond {'FAILS' if tied else 'HOLDS'} for tau")
    for Q in tied[:3]:
        sep = card_frac_separated(P, Q)
        K = nx.from_numpy_array(np.array(P.twist(Q), dtype=int))
        print(f"    Q = {Q}: cut {P.is_cut(Q)}; TW isomorphic to G: {nx.is_isomorphic(G, K)}; same-index cards NOT "
              f"fractionally isomorphic: {len(sep)} of {N} (WF hypothesis for this Q: {len(sep) == 0})")


if __name__ == "__main__":
    main()
