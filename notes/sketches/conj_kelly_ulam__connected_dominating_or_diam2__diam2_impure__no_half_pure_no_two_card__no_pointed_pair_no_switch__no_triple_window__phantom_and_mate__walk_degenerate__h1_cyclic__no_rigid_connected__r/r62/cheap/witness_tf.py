#!/usr/bin/env python3
"""Round 62, line CHEAP: ONE explicit graph T8 (n = 20) with the leaf's metric clauses, H1 and a cyclic matching
graph on which the cheap regime does NOT reach the length-3 words (4 * s' + 1 > n).  Scripts only; not a result.

T8 is triangle-free (tf_search.py 20 8, seed 38: random greedy tau-invariant maximal triangle-free graph).  In a
triangle-free graph the only connected rooted patterns on <= 4 vertices with nonzero counts are the rooted trees
and C4: at most 9 vectors.  T8 has 12 tau-orbits, so s' >= 5 and 4 * s' + 1 >= 21 > 20.
Checked below, literally against the Lean encodings (pmlib): (1) tau involutive automorphism, |Aut|; (2) H1 part 3,
exact nullspace form; (3) connected, co-connected, diam G = diam Gc = 2; (4) MG cyclic, with a 4-cycle;
(5) D, least Krylov bound r, regime; (6) s' and s_T (exact ranks); (7) WD status: all classes of E(MG) modulo
cuts against the full diagonal tie; (8) for every tied non-cut class: shortest Q-odd cycle, WF hypothesis.
Usage: python3 witness_tf.py"""
import os, sys, itertools
import numpy as np, networkx as nx
from sympy import Matrix
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from cheap_lib import Prof, cost, card_frac_separated
from cheap_profiles import tied_classes

G6 = b"SKhWGOqKSHhEOq_pHQCJ?K?or?E@_W?Xw"
G = nx.from_graph6_bytes(G6); n = 20; p = 8
tau = [x ^ 1 if x < 2 * p else x for x in range(n)]
A = nx.to_numpy_array(G, nodelist=range(n), dtype=int)
print("T8: graph6", G6.decode(), " n =", n, " edges =", G.number_of_edges())
print("edge list:", sorted(tuple(sorted(e)) for e in G.edges()))
P = Prof(n, A.tolist(), tau)
from networkx.algorithms.isomorphism import GraphMatcher
print("(1) tau = (0 1)(2 3)...(14 15), fixed", P.fixed, ": involutive automorphism ok; p =", P.p,
      "; |Aut G| =", sum(1 for _ in GraphMatcher(G, G).isomorphisms_iter()))
print("    triangles:", sum(nx.triangles(G).values()) // 3)
rows = [list(map(int, w)) for w in P.wv] + [list(map(int, x)) for x in P.inds]
ns = Matrix(rows).nullspace()
h1 = all(all(v[tau[x]] == -v[x] for x in range(n)) for v in ns)
print("(2) H1 part 3 (exact nullspace, dim", len(ns), "):", h1, "; rank W =", P.rankW, "= orbits", P.orbits)
assert h1 and P.H1 and len(ns) == P.p
print("(3) (conn G, conn Gc, diam G, diam Gc) =", P.metric()); assert P.metric() == (True, True, 2, 2)
M = P.MG
c4 = [(a, b) for a, b in itertools.combinations(M.nodes(), 2) if len(set(M[a]) & set(M[b])) >= 2]
print("(4) MG: edges", sorted(P.medges), "; forest:", nx.is_forest(M), "; components",
      [sorted(c) for c in nx.connected_components(M)], "; a 4-cycle through opposite vertices", c4[0],
      sorted(set(M[c4[0][0]]) & set(M[c4[0][1]]))[:2])
assert not nx.is_forest(M) and c4
print(f"(5) degrees {P.degvals}, D = {P.D}; least Krylov bound r = {P.r}; M = max(r, D) = {P.M};"
      f" regime 1+3D+r <= n: {1+3*P.D+P.r} <= {n}: {1+3*P.D+P.r <= n}; stage-1 pattern range k <= {n-P.M}")
s, ranks, npat = cost(P, 6)
t, tranks, tnpat = cost(P, 7, trees_only=True)
print(f"(6) connected rooted patterns: ranks by size {ranks} (patterns {npat}) => s' = {s}")
print(f"    rooted trees:              ranks by size {tranks} (trees {tnpat}) => s_T = {t}")
print(f"    side conditions s'+M <= n: {s+P.M <= n}; s'+s_T <= n: {s+t <= n}; cheap pattern range k <= n-s' = {n-s}")
cap = (n - 1) // s
print(f"    cheap_no_bad reaches closed sequences of length <= floor((n-1)/s') = {cap}; 4*s'+1 <= n: {4*s+1} <= {n}: {4*s+1 <= n}")
print(f"    cheap_cut condition p*s'+1 <= n: {P.p*s+1} <= {n}: {P.p*s+1 <= n}")
Qs, tot = tied_classes(P)
print(f"(7) non-cut classes of E(MG) mod cuts: {tot}; with the full diagonal tie (k <= 2n+2): {len(Qs)} => WDCond for tau: {len(Qs) == 0}")
for Q in Qs:
    K = P.twist(Q); Kg = nx.from_numpy_array(np.array(K, dtype=int))
    sep = card_frac_separated(P, Q)
    print(f"(8) tied non-cut Q = {Q}: shortest Q-odd cycle {P.odd_girth(Q)}; TW isomorphic to G: {nx.is_isomorphic(G, Kg)};"
          f" same-index cards not fractionally isomorphic: {len(sep)}/{n}")
