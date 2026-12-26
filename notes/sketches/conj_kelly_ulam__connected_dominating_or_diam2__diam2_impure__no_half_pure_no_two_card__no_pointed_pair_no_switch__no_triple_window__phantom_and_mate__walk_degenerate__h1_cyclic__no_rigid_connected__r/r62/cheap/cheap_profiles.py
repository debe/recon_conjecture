#!/usr/bin/env python3
"""Round 62, line CHEAP: the cheap regime on the three known D2 & H1 & notWD profiles W2, W6, W7.
Scripts only; nothing here is a result.  For each profile: s', s_T, the side conditions of `pm_cheap_stage1`
(s' + max(r, D) <= n) and `pm_cheap_two` (s' + s_T <= n), the pattern range k <= n - s', the pinned-word cap
of `cheap_no_bad` ((L + 1) * s' + 1 <= n: no Q-odd closed sequence of length <= floor((n - 1)/s')), the class
condition of `cheap_cut` (p * s' + 1 <= n), and for the known tied non-cut Q the shortest Q-odd cycle."""
import os, sys, io, contextlib, runpy, itertools
import numpy as np, networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from cheap_lib import Prof, cost  # noqa: E402


def report(name, P, Qs):
    n = P.n
    print(f"== {name}: n={n} p={P.p} fixed={len(P.fixed)} orbits={P.orbits} H1={P.H1} metric={P.metric()}")
    print(f"   D={P.D} r={P.r} M=max(r,D)={P.M}; stage-1 pattern range k <= n-M = {n-P.M}; regime 1+3D+r<=n: {1+3*P.D+P.r <= n}")
    s, ranks, npat = cost(P, 5)
    t, tranks, tnpat = cost(P, 7, trees_only=True)
    print(f"   all connected rooted patterns: ranks by size {ranks} (patterns {npat})  => s' = {s}")
    print(f"   rooted trees only:             ranks by size {tranks} (trees {tnpat})  => s_T = {t}")
    if s is None or t is None:
        print("   cost not reached in the computed range"); return
    print(f"   side conditions: s'+M<=n: {s+P.M} <= {n}: {s+P.M <= n};  s'+s_T<=n: {s+t} <= {n}: {s+t <= n}")
    print(f"   cheap pattern range: k <= n-s' = {n-s} (tree cost alone: k <= n-s_T = {n-t})")
    cap = (n - 1) // s
    print(f"   cheap_no_bad: no Q-odd closed sequence of length <= floor((n-1)/s') = {cap} (length-3 words / 4-cycles reached: {4*s+1 <= n})")
    print(f"   cheap_cut condition p*s'+1<=n: {P.p*s+1} <= {n}: {P.p*s+1 <= n};  longest cycle of MG <= p = {P.p}")
    for Q in Qs:
        og = P.odd_girth(Q)
        print(f"   tied non-cut Q={sorted(Q)}: shortest Q-odd cycle {og}; excluded by cheap_no_bad: {og is not None and og <= cap}")


def w2():
    G = nx.from_graph6_bytes(b"R?Ku]YiTTIJOe[XkQuBR_ooB?~@eEO"); n = 19
    tau = [x ^ 1 if x < 16 else x for x in range(n)]
    return Prof(n, nx.to_numpy_array(G, nodelist=range(n), dtype=int).tolist(), tau)


def w6():
    with contextlib.redirect_stdout(io.StringIO()):
        g = runpy.run_path(os.path.join(HERE, "..", "..", "r57", "cardsign", "witness_w6.py"))
    n, tau, E = g["n"], g["tau"], g["E"]
    A = [[int(frozenset((a, b)) in E) for b in range(n)] for a in range(n)]
    return Prof(n, A, tau)


def w7():
    G = nx.from_graph6_bytes(b"S?~uEAiTTIJOe[XkQvzR}KNor{M]W@e]C"); n = 20
    tau = [x ^ 1 if x < 16 else x for x in range(n)]
    return Prof(n, nx.to_numpy_array(G, nodelist=range(n), dtype=int).tolist(), tau)


def tied_classes(P):
    """all non-cut classes of E(MG) modulo cuts with the full diagonal tie (k <= 2n+2)."""
    T = nx.minimum_spanning_tree(P.MG)
    co = [tuple(sorted(e)) for e in P.MG.edges() if not T.has_edge(*e)]
    ri = {a: i for i, a in enumerate(P.reps)}; m = len(P.reps)
    B8 = np.array([[int(P.B[a, b]) for b in P.reps] for a in P.reps], dtype=object)
    pw = [np.identity(m, dtype=object)]
    for _ in range(2 * P.n + 2):
        pw.append(pw[-1].dot(B8))
    dg = [[X[i, i] for i in range(m)] for X in pw]
    out = []
    for mm in range(1, len(co) + 1):
        for S in itertools.combinations(co, mm):
            X = B8.copy()
            for a, b in S:
                X[ri[a], ri[b]] *= -1; X[ri[b], ri[a]] *= -1
            Y = np.identity(m, dtype=object); ok = True
            for k in range(1, 2 * P.n + 3):
                Y = Y.dot(X)
                if [Y[i, i] for i in range(m)] != dg[k]:
                    ok = False; break
            if ok:
                out.append(list(S))
    return out, 2 ** len(co) - 1


if __name__ == "__main__":
    report("W2", w2(), [[(2, 10), (2, 12), (4, 10), (4, 12)], [(2, 10), (2, 12), (4, 12), (4, 14), (6, 10), (6, 14)]])
    P7 = w7(); Qs, tot = tied_classes(P7)
    print(f"(W7: {len(Qs)} of {tot} non-cut classes mod cuts have the full diagonal tie)")
    report("W7", P7, Qs)
    try:
        report("W6", w6(), [[(13, 22), (13, 24), (15, 22), (15, 24), (17, 26), (24, 26), (26, 28)]])
    except Exception as e:  # W6 script layout may differ
        print("W6 skipped:", repr(e))
