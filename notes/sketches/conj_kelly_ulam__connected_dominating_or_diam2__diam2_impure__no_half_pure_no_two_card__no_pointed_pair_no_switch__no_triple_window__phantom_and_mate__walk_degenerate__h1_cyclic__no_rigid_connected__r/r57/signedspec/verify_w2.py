#!/usr/bin/env python3
"""Round 57 signedspec: independent re-checks on the ONE witness W2 (decorated Hadamard K_{4,4}, n = 19).
 a. sanity of the colour-refinement comparison: for a CUT Q every card comparison must come out equal;
 b. the statement's own notion (fractional isomorphism = LP feasibility of the doubly stochastic
    intertwiner, exactly the matrix condition of the candidate child) agrees with colour refinement:
    infeasible at every non-fixed card, feasible at the three fixed-point cards, for the non-cut Q;
 c. the signed diagonal tie in the literal encoding of the walk_diag statement (n x n matrices,
    representatives a < tau a, entries on Q negated), k = 0..2n."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from profile_lib import *
import numpy as np
from scipy.optimize import linprog

H = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]
NP = 8
medges = {(r, 4 + c): H[r][c] for r in range(4) for c in range(4)}
Q = [(1, 5), (1, 6), (2, 5), (2, 6)]
n, adj = build(NP, medges, 0, 3, 0.5, 0.5)
K = twist(adj, NP, Q)
T = tau_of(NP)

def frac_feasible(CG, CK):
    m = len(CG); N = m * m
    A_eq, b_eq = [], []
    for a in range(m):
        row = np.zeros(N); row[a * m:(a + 1) * m] = 1; A_eq.append(row); b_eq.append(1)
    for b in range(m):
        row = np.zeros(N); row[b::m] = 1; A_eq.append(row); b_eq.append(1)
    for a in range(m):
        for c in range(m):
            row = np.zeros(N)
            for b in range(m):
                row[b * m + c] += CG[a][b]      # (A_G X)[a][c]
                row[a * m + b] -= CK[b][c]      # (X A_K)[a][c]
            A_eq.append(row); b_eq.append(0)
    res = linprog(np.zeros(N), A_eq=np.array(A_eq), b_eq=np.array(b_eq), bounds=(0, None), method="highs")
    return res.status == 0

# a. cut sanity
S = {1, 4, 6}
Qcut = [e for e in medges if (e[0] in S) != (e[1] in S)]
assert is_cut(NP, set(medges), Qcut)
Kc = twist(adj, NP, Qcut)
rc = compare_cards(adj, Kc, do_wl2=False)
print("a. cut Q (S = {1,4,6}): cards with equal 1-WL:", len(rc["wl1"]), "of", n, "; isomorphic cards:", len(rc["iso"]), "of", n,
      "; G ~ K:", nx.is_isomorphic(to_nx(adj), to_nx(Kc)))
# b. LP
feas = [v for v in range(n) if frac_feasible(card(adj, v), card(K, v))]
print("b. non-cut Q: cards where the doubly stochastic intertwiner exists (LP feasible):", feas,
      "; fixed points:", list(range(2 * NP, n)))
feas_c = [v for v in range(n) if frac_feasible(card(adj, v), card(Kc, v))]
print("   cut Q: LP feasible at", len(feas_c), "of", n, "cards")
# c. literal encoding of the diagonal tie
rep = lambda x: x < T(x)
Qs = {frozenset((2 * a, 2 * b)) for a, b in Q}
Bl = [[(adj[a][b] - adj[a][T(b)]) if rep(a) and rep(b) else 0 for b in range(n)] for a in range(n)]
BQ = [[(-1 if frozenset((a, b)) in Qs else 1) * Bl[a][b] for b in range(n)] for a in range(n)]
assert all(BQ[a][b] == ((K[a][b] - K[a][T(b)]) if rep(a) and rep(b) else 0) for a in range(n) for b in range(n))
mg = {frozenset((a, b)) for a in range(n) for b in range(n) if rep(a) and rep(b) and adj[a][b] != adj[a][T(b)] and a != b}
print("c. Q subset of E(M) (literal M):", Qs <= mg, "; literal diagonal tie for k <= 2n:", diag_tie(Bl, BQ, 2 * n),
      "; Q literal cut:", is_cut(NP, set(medges), Q))
