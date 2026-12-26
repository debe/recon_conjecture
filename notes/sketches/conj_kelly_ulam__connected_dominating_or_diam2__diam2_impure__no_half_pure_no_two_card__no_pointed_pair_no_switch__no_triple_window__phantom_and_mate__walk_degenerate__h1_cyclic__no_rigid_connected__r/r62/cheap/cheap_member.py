#!/usr/bin/env python3
"""Round 62, line CHEAP: non-vacuity of `CheapClass` (hypotheses of `cheap_reconstructible`): ONE explicit graph
with H1, SpanBound s', TreeSpan s_T, s' + s_T <= n and p * s' + 1 <= n, plus the leaf's metric clauses and a
cyclic matching graph.  Random tau-invariant graph, stopped at the first hit (not an enumeration).  Script only.
Its WD status is reported: a member that satisfies WD is already in a checked class."""
import sys, random, itertools
import numpy as np, networkx as nx
from sympy import Matrix
from cheap_lib import Prof, cost
from cheap_profiles import tied_classes

n, p = 17, 4
for seed in range(0, 5000):
    rng = random.Random(seed)
    tau = [x ^ 1 if x < 2 * p else x for x in range(n)]
    A = np.zeros((n, n), dtype=int)
    for x, y in itertools.combinations(range(n), 2):
        if (x, y) <= tuple(sorted((tau[x], tau[y]))):
            e = rng.random() < 0.5
            A[x, y] = A[y, x] = A[tau[x], tau[y]] = A[tau[y], tau[x]] = int(e)
    P = Prof(n, A.tolist(), tau)
    if not P.H1 or P.metric() != (True, True, 2, 2) or nx.is_forest(P.MG):
        continue
    s, ranks, _ = cost(P, 4)
    if s is None or P.p * s + 1 > n:
        continue
    t, tranks, _ = cost(P, 7, trees_only=True)
    if t is None or s + t > n:
        continue
    G = nx.from_numpy_array(A)
    rows = [list(map(int, w)) for w in P.wv] + [list(map(int, x)) for x in P.inds]
    ns = Matrix(rows).nullspace()
    h1 = all(all(v[tau[x]] == -v[x] for x in range(n)) for v in ns)
    Qs, tot = tied_classes(P)
    print("C4: seed", seed, "graph6", nx.to_graph6_bytes(G, header=False).decode().strip(), "n", n, "edges", G.number_of_edges())
    print("   tau = (0 1)(2 3)(4 5)(6 7), fixed 8..16; p =", P.p, "orbits", P.orbits)
    print("   H1 part 3 (exact nullspace, dim", len(ns), "):", h1, "; metric", P.metric())
    print("   MG edges", sorted(P.medges), "cycle basis lengths", sorted(len(c) for c in nx.cycle_basis(P.MG)))
    print(f"   D={P.D} r={P.r}; ranks all patterns {ranks} => s'={s}; ranks trees {tranks} => s_T={t}")
    print(f"   CheapClass: s'+s_T <= n: {s+t} <= {n}; p*s'+1 <= n: {P.p*s+1} <= {n}  => member")
    print(f"   regime 1+3D+r <= n: {1+3*P.D+P.r <= n} (NoRegime member: {1+3*P.D+P.r > n})")
    print(f"   WD: non-cut classes mod cuts {tot}, with full diagonal tie {len(Qs)} => WDCond for tau: {len(Qs) == 0}")
    break
