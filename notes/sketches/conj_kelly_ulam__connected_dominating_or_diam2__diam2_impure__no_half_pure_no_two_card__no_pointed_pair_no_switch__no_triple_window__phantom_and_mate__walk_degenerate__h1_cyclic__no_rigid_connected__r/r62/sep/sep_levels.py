#!/usr/bin/env python3
"""Round 62, line SEP: at which pattern size do rooted patterns first tell G^Q from G?

For ONE explicit graph (W7 of round 61 or W8 of build_w8.py) and each non-cut class Q with the full diagonal
tie (WD hypothesis), compute
  * the leaf clauses: tau involutive automorphism, H1 (exact nullspace form, literal Lean encoding),
    diam G = diam Gc = 2, MG cyclic, D, least Krylov bound r, regime, k0 = n - max(r, D);
  * WD status (diagonal tie), WF status (same-index cards fractionally isomorphic), odd girth l of Q;
  * for k = 1, 2, ...: EXACT comparison, at every vertex x, of the multisets of rooted induced subgraphs
    {(X[S], x) : x in S, |S| = k} for X = G and X = G^Q (equality for all k' <= k is equivalent to equality
    of all rooted homomorphism counts of patterns on <= k vertices, i.e. the Lean `rh`).  Only the
    subsets S whose orbit image is Q-unbalanced are enumerated: on the balanced ones the Lean bijection
    `twEquiv` (r62_sep.lean) matches the two sides; the script re-checks that claim for k <= KFULL by
    comparing the full multisets.
Scripts only; nothing here is a result.  Usage: python3 sep_levels.py W7|W8 [kmax]"""
import os, sys, itertools, time
from collections import Counter
import numpy as np, networkx as nx
from sympy import Matrix
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pmlib import Prof, card_frac_separated

GRAPHS = {
    "W7": (b"S?~uEAiTTIJOe[XkQvzR}KNor{M]W@e]C", 20),
    "W8": (b"T????AiTTJjUe^XnQvzR}K{~??u^wPw?K?NK", 21),
}
name = sys.argv[1] if len(sys.argv) > 1 else "W8"
g6, n = GRAPHS[name]
KFULL = 4
G = nx.from_graph6_bytes(g6)
tau = [x ^ 1 if x < 16 else x for x in range(n)]
A = nx.to_numpy_array(G, nodelist=range(n), dtype=int)
P = Prof(n, A.tolist(), tau)
print(f"{name}: n = {n}, edges = {G.number_of_edges()}, graph6 {g6.decode()}")
print("edge list:", sorted(tuple(sorted(e)) for e in G.edges()))
rows = [list(map(int, w)) for w in P.wv] + [list(map(int, x)) for x in P.inds]
ns = Matrix(rows).nullspace()
h1 = all(all(v[tau[x]] == -v[x] for x in range(n)) for v in ns)
print(f"(1) tau involutive automorphism: ok; fixed {P.fixed}; p = {P.p}")
print(f"(2) H1 part 3 (exact nullspace of walk vectors k <= n+1 and degree indicators, dim {len(ns)}): {h1}; rank W = {P.rankW} = orbits {P.orbits}")
assert h1 and P.H1 and len(ns) == P.p
r, D, M = P.r, P.D, P.M
k0 = n - M
print(f"(3) degrees {P.degvals}, D = {D}; least Krylov bound r = {r}; regime 1+3D+r <= n: {1+3*D+r} <= {n}: {1+3*D+r <= n}; k0 = n - max(r, D) = {k0}")
print("(4) (conn G, conn Gc, diam G, diam Gc) =", P.metric(), "; MG edges", len(P.medges),
      "; MG cyclic:", len(P.medges) > P.p - nx.number_connected_components(P.MG))
reps = P.reps
ri = {a: i for i, a in enumerate(reps)}
side = nx.bipartite.color(P.MG)
print("    homogeneous blocks between pairs on one side (a, b, value):",
      [(a, b, int(P.A[a, b])) for a, b in itertools.combinations(reps, 2) if not P.MG.has_edge(a, b)])
print("    inner edges:", [int(P.A[a, tau[a]]) for a in reps], "; fixed attachments:",
      {v: [a for a in reps if P.A[a, v]] for v in P.fixed})

T = nx.minimum_spanning_tree(P.MG)
co = [tuple(sorted(e)) for e in P.MG.edges() if not T.has_edge(*e)]
B8 = np.array([[int(P.B[a, b]) for b in reps] for a in reps], dtype=object)


def tied8(Q):
    X = B8.copy()
    for a, b in Q:
        X[ri[a], ri[b]] *= -1; X[ri[b], ri[a]] *= -1
    P0 = np.identity(8, dtype=object); P1 = np.identity(8, dtype=object)
    for _ in range(2 * n + 2):
        P0 = P0.dot(B8); P1 = P1.dot(X)
        if any(P0[i, i] != P1[i, i] for i in range(8)):
            return False
    return True


Qs = [list(S) for m in range(1, len(co) + 1) for S in itertools.combinations(co, m) if tied8(S)]
print(f"    non-cut classes of E(MG) mod cuts: {2**len(co)-1}; with the full diagonal tie (WD hypothesis): {len(Qs)} => WDCond fails: {len(Qs) > 0}")

rep = [min(v, tau[v]) for v in range(n)]


def canon(rows):
    """canonical form of a rooted graph: rows = adjacency bitmasks on 0..k-1, vertex 0 is the root."""
    k = len(rows)
    col = [0 if i == 0 else 1 + bin(rows[i]).count("1") * 2 + ((rows[i] >> 0) & 1) for i in range(k)]
    while True:
        sig = [(col[i], tuple(sorted(col[j] for j in range(k) if (rows[i] >> j) & 1))) for i in range(k)]
        keys = {s: t for t, s in enumerate(sorted(set(sig)))}
        new = [keys[s] for s in sig]
        if len(set(new)) == len(set(col)):
            col = new
            break
        col = new
    cells = {}
    for i in range(k):
        cells.setdefault(col[i], []).append(i)
    order_cells = [cells[c] for c in sorted(cells)]
    best = None
    for perm in itertools.product(*[itertools.permutations(c) for c in order_cells]):
        order = [v for c in perm for v in c]
        code = 0
        for i in range(k):
            ri_ = rows[order[i]]
            for j in range(i + 1, k):
                code = (code << 1) | ((ri_ >> order[j]) & 1)
        if best is None or code < best:
            best = code
    return (tuple(len(c) for c in order_cells), best)


cache = {}


def key(adj, S):
    """S = tuple, S[0] the root; adj = list of neighbour bitmasks over 0..n-1."""
    k = len(S)
    rows = []
    for i in range(k):
        m = adj[S[i]]; r_ = 0
        for j in range(k):
            if (m >> S[j]) & 1:
                r_ |= 1 << j
        rows.append(r_)
    t = tuple(rows)
    c = cache.get(t)
    if c is None:
        c = canon(rows); cache[t] = c
    return c


def bits(Am):
    return [sum(1 << y for y in range(n) if Am[x][y]) for x in range(n)]


adjG = bits(P.A)
roots = reps + P.fixed
kmax = int(sys.argv[2]) if len(sys.argv) > 2 else k0

for Q in Qs:
    Qs_ = {frozenset(e) for e in Q}
    K = P.twist(Q)
    adjK = bits(K)
    Kg = nx.from_numpy_array(np.array(K, dtype=int))
    ell = P.odd_girth(Q)
    sep = card_frac_separated(P, Q)
    print(f"-- Q = {Q}: cut {P.is_cut(Q)}; odd girth l = {ell}; TW isomorphic to G: {nx.is_isomorphic(G, Kg)}; "
          f"diag tie failure k <= 2n+2: {P.diag_tie(Q, 2*n+2)} (None = WD hypothesis holds); "
          f"cards not fractionally isomorphic: {len(sep)} of {n} (0 would be the WF hypothesis)")
    # balanced[mask over reps]: Q restricted to the induced matching graph is a cut
    bal = {}
    for mask in range(1 << len(reps)):
        U = [reps[i] for i in range(len(reps)) if (mask >> i) & 1]
        lab = {}; ok = True
        for s in U:
            if s in lab:
                continue
            lab[s] = 0; st = [s]
            while st and ok:
                a = st.pop()
                for b in P.MG[a]:
                    if b not in ri or not (mask >> ri[b]) & 1:
                        continue
                    t = lab[a] ^ (frozenset((a, b)) in Qs_)
                    if b not in lab:
                        lab[b] = t; st.append(b)
                    elif lab[b] != t:
                        ok = False; break
            if not ok:
                break
        bal[mask] = ok
    omask = [1 << ri[rep[v]] if rep[v] in ri else 0 for v in range(n)]
    first = None
    for k in range(1, kmax + 1):
        t0 = time.time()
        sepv = []; nunb = 0; example = None
        for x in roots:
            others = [v for v in range(n) if v != x]
            cG = Counter(); cK = Counter()
            for sub in itertools.combinations(others, k - 1):
                m = omask[x]
                for v in sub:
                    m |= omask[v]
                if bal[m]:
                    if k <= KFULL:      # re-check of the Lean bijection: full multisets
                        S = (x,) + sub
                        cG[("b", key(adjG, S))] += 1; cK[("b", key(adjK, S))] += 1
                    continue
                nunb += 1
                S = (x,) + sub
                cG[key(adjG, S)] += 1; cK[key(adjK, S)] += 1
            if cG != cK:
                sepv.append(x)
                if example is None:
                    d = [(t, cG[t] - cK[t]) for t in set(cG) | set(cK) if cG[t] != cK[t]]
                    example = (x, len(d), sorted(d, key=lambda z: -abs(z[1]))[0])
        print(f"   k = {k}: unbalanced rooted subsets {nunb}; roots where the rooted k-decks differ: {sepv}"
              f"{'' if k > k0 else ' (inside stage-1 range)'}{' beyond stage-1 range' if k > k0 else ''}; {time.time()-t0:.0f}s", flush=True)
        if sepv:
            first = k
            x, nd, (t, diff) = example
            print(f"      example: root {x}: {nd} rooted types differ; type (cells {t[0]}, code {t[1]}) count G - TW = {diff}")
            break
    print(f"   FIRST separating pattern size: {first}; odd girth {ell}; k0 = {k0}")
