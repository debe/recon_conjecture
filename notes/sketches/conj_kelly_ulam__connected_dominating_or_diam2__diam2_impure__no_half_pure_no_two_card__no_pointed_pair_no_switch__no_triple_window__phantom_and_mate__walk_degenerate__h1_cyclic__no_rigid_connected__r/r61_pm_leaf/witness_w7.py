#!/usr/bin/env python3
"""Round 61 (C): ONE explicit graph W7 (n = 20) in the stage-1 regime of the pairing method on which the
transported closed-walk ties do not force a cut.  Scripts only; nothing here is a result.

W7 keeps the signed matching structure of W2 (round 57) and re-chooses the homogeneous blocks and the
fixed vertices (build_witness.py, seed 1, f = 4).  Checked below, literally against the Lean encodings:
  (1) tau involutive automorphism; (2) H1 part 3 in exact nullspace form (every rational vector orthogonal
  to all walk vectors wv_k, k <= n+1, and all degree-class indicators is tau-antisymmetric);
  (3) KrylovBound G r sharp, D, the regime 1 + 3D + r <= n and 1 + 4D <= n; (4) connected, co-connected,
  diam G = diam Gc = 2; (5) Q inside E(MG), not a cut; (6) WD hypothesis: diag((B^Q)^k) = diag(B^k), k <= 2n+2;
  (7) conclusion of deg_ind_tie for EVERY degree word in its range (and beyond), vertex form, index-wise;
  (8) WF hypothesis (same-index cards fractionally isomorphic, colour refinement); (9) where the remaining
  stage-1 conclusions (generator words with walk-vector letters, rooted patterns on <= 4 vertices) fail.
Usage: python3 witness_w7.py   (from this directory)"""
import os, sys, itertools
import numpy as np, networkx as nx
from sympy import Matrix
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pmlib import Prof, cw_diag, card_frac_separated

G = nx.from_graph6_bytes(b"S?~uEAiTTIJOe[XkQvzR}KNor{M]W@e]C")
n = 20
tau = [x ^ 1 if x < 16 else x for x in range(n)]
A = nx.to_numpy_array(G, nodelist=range(n), dtype=int)
print("W7: n =", n, " edges =", G.number_of_edges())
print("edge list:", sorted(tuple(sorted(e)) for e in G.edges()))
P = Prof(n, A.tolist(), tau)          # asserts (1)
print("(1) tau involutive automorphism: ok; fixed vertices", P.fixed, "; p =", P.p)

# (2) H1 part 3, nullspace form
rows = [list(map(int, w)) for w in P.wv] + [list(map(int, x)) for x in P.inds]
ns = Matrix(rows).nullspace()
h1 = all(all(v[tau[x]] == -v[x] for x in range(n)) for v in ns)
print("(2) H1 part 3 (exact nullspace, dim", len(ns), "):", h1, "; rank W =", P.rankW, "= orbits", P.orbits)
assert h1 and P.H1 and len(ns) == P.p

# (3) regime
r, D, M = P.r, P.D, P.M
print(f"(3) degrees {P.degvals}, D = {D}; Krylov dim {P.kry}, least r with KrylovBound = {r}; M = {M}")
print(f"    regime 1+3D+r <= n: {1+3*D+r} <= {n}: {1+3*D+r <= n};  1+4D <= n: {1+4*D <= n};  k = n-M = {n-M}")
Lmax = (n - 1 - M) // D
print(f"    deg_ind_tie range: word length L <= (n-1-M)/D = {Lmax};  pinned generator words: (L+1)M+1 <= n -> L <= {(n-1)//M - 1}")
assert 1 + 3 * D + r <= n and 1 + 4 * D <= n

# (4) metric clauses
print("(4) (conn G, conn Gc, diam G, diam Gc) =", P.metric())
assert P.metric() == (True, True, 2, 2)

from networkx.algorithms.isomorphism import GraphMatcher
auts = sum(1 for _ in GraphMatcher(G, G).isomorphisms_iter())
print("    |Aut G| =", auts, "; MG edges", len(P.medges), "cycle basis lengths", sorted(len(c) for c in nx.cycle_basis(P.MG)))

# all classes of E(MG) modulo cuts (subsets of the non-tree edges of a spanning tree) with the full diagonal tie
T = nx.minimum_spanning_tree(P.MG)
co = [tuple(sorted(e)) for e in P.MG.edges() if not T.has_edge(*e)]
ri = {a: i for i, a in enumerate(P.reps)}
B8 = np.array([[int(P.B[a, b]) for b in P.reps] for a in P.reps], dtype=object)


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
print(f"    non-cut classes of E(MG) mod cuts: {2**len(co)-1}; with the full diagonal tie: {len(Qs)}  => WDCond fails for tau: {len(Qs) > 0}")
atlas = [F for F in nx.graph_atlas_g() if 1 <= F.number_of_nodes() <= 4 and nx.is_connected(F)]
An = np.array(A, dtype=np.int64)


def rooted(Amat, F, root):
    nodes = list(F.nodes()); others = [v for v in nodes if v != root]
    vec = [0] * n
    for x in range(n):
        for img in itertools.product(range(n), repeat=len(others)):
            phi = dict(zip(others, img)); phi[root] = x
            if all(Amat[phi[a], phi[b]] for a, b in F.edges()):
                vec[x] += 1
    return vec


for Q in Qs:
    assert all(P.MG.has_edge(a, b) for a, b in Q)
    K = P.twist(Q)
    Kg = nx.from_numpy_array(np.array(K, dtype=int))
    print(f"-- Q = {Q}")
    print("(5) Q inside E(MG): True; cut:", P.is_cut(Q), "; shortest Q-odd cycle:", P.odd_girth(Q), "; TW isomorphic to G:", nx.is_isomorphic(G, Kg))
    print("(6) first k <= 2n+2 with diag((B^Q)^k) != diag(B^k):", P.diag_tie(Q, 2 * n + 2), "(None = WD hypothesis holds; Q not a cut => WDCond FAILS for tau)")
    for L in range(1, 7):
        bad = sum(1 for word in itertools.product(range(D), repeat=L)
                  if cw_diag(K, [P.inds[a] for a in word]) != cw_diag(P.A, [P.inds[a] for a in word]))
        print(f"(7) degree-indicator words of length {L} ({'IN' if L <= Lmax else 'beyond'} deg_ind_tie range): {bad} of {D**L} separate TW from G")
    sep = card_frac_separated(P, Q)
    print(f"(8) same-index cards NOT fractionally isomorphic: {len(sep)} of {n}  => this Q {'fails' if sep else 'satisfies'} the WF hypothesis")
    # (9a) ALL generator words inside the stage-1 range: letters wv_j (cost j vertices; for D = 2 the degree
    #      letters are affine in wv_0, wv_1), pattern size 1 + L + sum j <= n - M
    tot = bad = 0; first = None
    for L in range(1, n - M):
        for word in itertools.product(range(0, n - M), repeat=L):
            if 1 + L + sum(word) > n - M:
                continue
            tot += 1
            cols = [P.wv[j] for j in word]
            if cw_diag(K, cols) != cw_diag(P.A, cols):
                bad += 1; first = first or word
    print(f"(9a) walk-vector words [wv_j..] with pattern size 1+L+sum j <= {n-M} (stage-1 range): {bad} of {tot} separate TW from G; first {first}")
    first = None
    for word in itertools.product(range(0, 4), repeat=3):
        cols = [P.wv[j] for j in word]
        if cw_diag(K, cols) != cw_diag(P.A, cols):
            first = word; break
    print(f"     beyond the range, length 3, j < 4: first separating word {first} (pattern size {4 + sum(first) if first else '-'})")
    # (9b) rooted patterns on <= 4 vertices
    Kn = np.array(K, dtype=np.int64)
    out = []
    for F in atlas:
        for root in F.nodes():
            if rooted(Kn, F, root) != rooted(An, F, root):
                out.append((F.number_of_nodes(), F.number_of_edges(), root)); break
    cl = lambda Am: [sum(1 for T3 in itertools.combinations([y for y in range(n) if Am[x, y]], 3) if Am[T3[0], T3[1]] and Am[T3[0], T3[2]] and Am[T3[1], T3[2]]) for x in range(n)]
    print("     4-cliques through each vertex, G :", cl(An)); print("     4-cliques through each vertex, TW:", cl(Kn))
    print("(9b) connected rooted patterns on <= 4 vertices (all inside stage-1 range) separating TW from G index-wise (|V|,|E|,root):", out)
