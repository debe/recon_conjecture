#!/usr/bin/env python3
"""Round 68, line FIXED: calibration of FixedWalkRecog / FixedCRRecog on named witnesses (no enumeration).

For a graph G with involution tau (x^1 below 16, identity above) and each tau-fixed vertex x:
  seeds   c(z) = ((A0^k)_zz)_{k<=n}, A0 = adjacency of G - x          (round 0 of the Lean `CR`)
  CR      colour refinement of G - x started from the seeds, to stability  (Lean `CR (del A x) m`, all m)
  plain   colour refinement of G - x from the trivial colouring          (comparison only)
Reported per x: number of tau-orbits of G - x, number of classes of each colouring, whether N(x) is a union of
classes (FixedWalkRecog = round 0, FixedCRRecog = stable seeded), the merged orbits and a residual pair.
Also: is the card quotient-rigid at x (hypothesis of the checked `__q` class)?
Exact integer arithmetic.  Usage: python3 calib_fixed.py"""
import os, sys, itertools
import networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pmlib import Prof

WIT = {
    "W7": b"S?~uEAiTTIJOe[XkQvzR}KNor{M]W@e]C",
    "T8": b"SKhWGOqKSHhEOq_pHQCJ?K?or?E@_W?Xw",
    "W8": b"T????AiTTJjUe^XnQvzR}K{~??u^wPw?K?NK",
}


def matmul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def seeds(A0):
    n = len(A0)
    P = [[int(i == j) for j in range(n)] for i in range(n)]
    out = [[] for _ in range(n)]
    for _ in range(n + 1):
        for z in range(n):
            out[z].append(P[z][z])
        P = matmul(P, A0)
    return [tuple(v) for v in out]


def refine(A0, col):
    n = len(A0)
    col = list(col)
    rounds = 0
    while True:
        new = [(col[z], tuple(sorted((col[y] for y in range(n) if A0[z][y]), key=repr))) for z in range(n)]
        # canonical renaming
        names = {}
        ren = [names.setdefault(c, len(names)) for c in new]
        if len(set(ren)) == len(set(col)):
            return ren, rounds
        col = ren
        rounds += 1


def classes(col, verts):
    d = {}
    for z, c in zip(verts, col):
        d.setdefault(c, []).append(z)
    return list(d.values())


def quotient_rigid(n, A, tau, x):
    """`__q` hypothesis at x: every e with e x = x, e tau = tau e, preserving the unsigned types
    (both, any) of all pairs a, b != x, is orbitwise.  Equivalent: the decorated quotient of G - x has no
    non-trivial automorphism (orbit size, inner edge, and the two type bits on orbit pairs)."""
    orbs = sorted({tuple(sorted((v, tau[v]))) for v in range(n) if v != x})
    Qg = nx.Graph()
    for i, o in enumerate(orbs):
        a = o[0]
        Qg.add_node(i, c=(len(set(o)), A[a][tau[a]]))
    for i, j in itertools.combinations(range(len(orbs)), 2):
        a, b = orbs[i][0], orbs[j][0]
        t = (int(A[a][b] and A[a][tau[b]]), int(A[a][b] or A[a][tau[b]]))
        Qg.add_edge(i, j, t=t)
    GM = nx.isomorphism.GraphMatcher(Qg, Qg, node_match=lambda u, v: u["c"] == v["c"],
                                     edge_match=lambda u, v: u["t"] == v["t"])
    cnt = 0
    nontriv = None
    for m in GM.isomorphisms_iter():
        cnt += 1
        if nontriv is None and any(k != v for k, v in m.items()):
            nontriv = {orbs[k]: orbs[v] for k, v in m.items() if k != v}
        if cnt > 200000:
            break
    return cnt, nontriv


def run(name, g6):
    G = nx.from_graph6_bytes(g6)
    n = G.number_of_nodes()
    A = [[int(G.has_edge(i, j)) for j in range(n)] for i in range(n)]
    tau = [v ^ 1 if v < 16 else v for v in range(n)]
    P = Prof(n, A, tau)   # asserts tau involutive automorphism
    Gc = nx.complement(G)
    print(f"== {name}: n = {n}, fixed = {P.fixed}, pairs = {P.p}, H1 (rank form) = {P.H1}, degrees = {P.degvals}, "
          f"diam G = {nx.diameter(G)}, diam Gc = {nx.diameter(Gc)}")
    anyrec = False
    for x in P.fixed:
        verts = [v for v in range(n) if v != x]
        A0 = [[A[a][b] for b in verts] for a in verts]
        Nx = {v for v in verts if A[x][v]}
        orbs = {tuple(sorted((v, tau[v]))) for v in verts}
        s = seeds(A0)
        names = {}
        s0 = [names.setdefault(c, len(names)) for c in s]
        cr, rounds = refine(A0, s0)
        plain, prounds = refine(A0, [0] * len(verts))
        res = {}
        for lab, col in (("walk0", s0), ("seededCR", cr), ("plainCR", plain)):
            cl = classes(col, verts)
            bad = [c for c in cl if 0 < len(Nx & set(c)) < len(c)]
            res[lab] = (len(cl), not bad, bad)
        cnt, nontriv = quotient_rigid(n, A, tau, x)
        anyrec = anyrec or res["seededCR"][1]
        print(f" x = {x}: |N(x)| = {len(Nx)}, orbits of G-x = {len(orbs)}; "
              f"classes walk0/seededCR/plainCR = {res['walk0'][0]}/{res['seededCR'][0]}/{res['plainCR'][0]} "
              f"(rounds {rounds}/{prounds}); FixedWalkRecog = {res['walk0'][1]}, FixedCRRecog = {res['seededCR'][1]}, "
              f"plain-CR recog = {res['plainCR'][1]}; quotient automorphisms of G-x = {cnt} (__q hypothesis at x: {cnt == 1})")
        for lab in ("walk0", "seededCR", "plainCR"):
            if not res[lab][1]:
                c = res[lab][2][0]
                z = next(v for v in c if v in Nx); z2 = next(v for v in c if v not in Nx)
                print(f"    {lab}: residual pair z = {z} in N(x), z' = {z2} not in N(x); mixed class = {sorted(c)}")
        merged = [sorted(c) for c in classes(cr, verts) if len({tuple(sorted((v, tau[v]))) for v in c}) > 1]
        print(f"    seeded-CR classes that merge several tau-orbits: {merged if merged else 'none'}")
        if nontriv:
            print(f"    a non-trivial quotient automorphism moves orbits: {nontriv}")
    print(f" => {name} in FixedCRClass (some fixed x recognised): {anyrec}")


if __name__ == "__main__":
    for k, v in WIT.items():
        run(k, v)
