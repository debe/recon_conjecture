#!/usr/bin/env python3
"""Round 57, line cardsign: ONE explicit graph W6 (n = 30), no enumeration of graphs.

PURPOSE: the hypothesis of the walk-blind remainder is satisfiable by G-ONLY data inside the metric
clauses.  W6 has an integral-H1 involution tau, diam G = diam G^c = 2, and a NON-CUT Q inside E(M)
with the full signed closed-walk diagonal tie (B^Q)^k_ii = B^k_ii.  So no statement of the form
   H1 and metric clauses  ==>  every tie Q is a cut          (a G-only closure of the remainder)
can hold: the card maps must enter beyond the tie.  (The round-56 review left open whether any H1
graph has a non-cut tie Q.)  K = G^Q is NOT card-aligned with G here (see (8)), so W6 is NOT a
member of the remainder and says nothing about the leaf itself.  Membership in the leaf class
(its 17 negated classes) is NOT checked.

Construction: the signed matching structure (M, sigma, inner edges, Q) of witness_w5.py is kept
verbatim; only the blocks between pairs that are NOT M-adjacent (complete or empty) and the
fixed-vertex attachments were re-chosen (third of three seeded completions tried; the first two
failed a diameter clause).  The matrix B and the cut condition depend only on the kept part.
Literal Lean encoding on Fin 30 (rep = min v (tau v), M = fromRel, twist as in the leaf).
"""
import os, sys
from fractions import Fraction
import networkx as nx
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), *(['..'] * 5), 'tools', 'search'))
from small_graphs import canon

n = 30
V = list(range(n))
tau = [1, 0, 2, 3, 5, 4, 7, 6, 9, 8, 11, 10, 12, 14, 13, 16, 15, 18, 17, 20, 19, 21, 23, 22, 25, 24, 27, 26, 29, 28]
EDGES = [
(0, 2), (0, 4), (0, 6), (0, 13), (0, 16), (0, 17), (0, 18), (0, 19), (0, 22), (0, 23), (1, 2), (1, 5), (1,
7), (1, 14), (1, 15), (1, 17), (1, 18), (1, 20), (1, 22), (1, 23), (2, 3), (2, 4), (2, 5), (2, 13), (2, 14),
(2, 19), (2, 20), (2, 21), (2, 22), (2, 23), (2, 24), (2, 25), (2, 26), (2, 27), (2, 28), (2, 29), (3, 4), (3,
5), (3, 6), (3, 7), (3, 13), (3, 14), (3, 15), (3, 16), (3, 21), (3, 28), (3, 29), (4, 5), (4, 6), (4, 7), (4,
8), (4, 9), (4, 10), (4, 11), (4, 12), (4, 21), (4, 22), (4, 24), (4, 25), (4, 26), (4, 27), (4, 28), (4, 29),
(5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (5, 21), (5, 23), (5, 24), (5, 25), (5, 26), (5,
27), (5, 28), (5, 29), (6, 7), (6, 15), (6, 16), (6, 17), (6, 18), (6, 19), (6, 20), (6, 23), (6, 24), (6,
25), (7, 15), (7, 16), (7, 17), (7, 18), (7, 19), (7, 20), (7, 22), (7, 24), (7, 25), (8, 9), (8, 12), (8,
19), (8, 20), (8, 26), (8, 28), (8, 29), (9, 12), (9, 19), (9, 20), (9, 27), (9, 28), (9, 29), (10, 11), (10,
12), (10, 13), (10, 14), (10, 23), (10, 25), (10, 26), (10, 27), (10, 28), (11, 12), (11, 13), (11, 14), (11,
22), (11, 24), (11, 26), (11, 27), (11, 29), (12, 17), (12, 18), (12, 21), (12, 22), (12, 23), (12, 26), (12,
27), (12, 28), (12, 29), (13, 16), (13, 19), (13, 21), (13, 22), (13, 24), (13, 28), (13, 29), (14, 15), (14,
20), (14, 21), (14, 23), (14, 25), (14, 28), (14, 29), (15, 20), (15, 22), (15, 24), (15, 26), (15, 28), (15,
29), (16, 19), (16, 23), (16, 25), (16, 27), (16, 28), (16, 29), (17, 18), (17, 21), (17, 24), (17, 26), (17,
28), (18, 21), (18, 25), (18, 27), (18, 29), (19, 26), (20, 27), (21, 22), (21, 23), (21, 24), (21, 25), (22,
24), (22, 26), (22, 27), (23, 25), (23, 26), (23, 27), (24, 26), (25, 27), (26, 28), (27, 29), (28, 29)]
E = {frozenset(e) for e in EDGES}
adj = lambda p, q: frozenset((p, q)) in E
print('n =', n, ' edges:', len(E))

# (1)
assert all(tau[tau[v]] == v for v in V)
assert all(adj(tau[p], tau[q]) == adj(p, q) for p in V for q in V if p != q)
print('(1) tau involutive automorphism: ok; fixed vertices:', [v for v in V if tau[v] == v])

# (2) H1 in rank form: walk vectors and degree-class indicators are tau-invariant and span Fix(tau).
#     (Then an integer f orthogonal to all of them has f + f.tau in Fix(tau) and orthogonal to Fix(tau), so f.tau = -f.)
def rank(rows):
    rows = [r[:] for r in rows]; rk = 0
    for col in range(len(rows[0])):
        piv = next((r for r in range(rk, len(rows)) if rows[r][col] != 0), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for r in range(len(rows)):
            if r != rk and rows[r][col] != 0:
                fac = rows[r][col] / rows[rk][col]
                rows[r] = [p - fac * q for p, q in zip(rows[r], rows[rk])]
        rk += 1
    return rk
nbr = [[q for q in V if q != p and adj(p, q)] for p in V]
deg = [len(nbr[p]) for p in V]
w = [Fraction(1)] * n; vecs = [w]
for _ in range(n):
    w = [sum(w[q] for q in nbr[p]) for p in V]; vecs.append(w)
vecs += [[Fraction(int(deg[p] == d)) for p in V] for d in sorted(set(deg))]
assert all(vec[v] == vec[tau[v]] for vec in vecs for v in V)
norb = len({frozenset((v, tau[v])) for v in V})
rk = rank(vecs)
print('(2) rank(walk, degree classes) =', rk, ' dim Fix(tau) =', norb, ' => H1', 'holds' if rk == norb else 'FAILS')
assert rk == norb == 17

# (3) metric clauses
G = nx.Graph(); G.add_nodes_from(V); G.add_edges_from(tuple(e) for e in E)
Gc = nx.complement(G)
assert nx.is_connected(G) and nx.is_connected(Gc)
print('(3) G, G^c connected; diam G =', nx.diameter(G), ', diam G^c =', nx.diameter(Gc))
assert nx.diameter(G) <= 2 and nx.diameter(Gc) <= 2

# (4) M, Q, twist (literal); cut test = consistency of the Q-parity labelling on every component of M
rep = lambda v: min(v, tau[v])
Mrel = lambda i, j: i < tau[i] and j < tau[j] and (adj(i, j) != adj(i, tau[j]))
Madj = lambda i, j: i != j and (Mrel(i, j) or Mrel(j, i))
reps = [v for v in V if v < tau[v]]
Medges = [(i, j) for i in reps for j in reps if i < j and Madj(i, j)]
Q = {frozenset((0, 4)), frozenset((0, 6))}
assert all(Madj(*tuple(e)) for e in Q)
Mg = nx.Graph(); Mg.add_nodes_from(reps); Mg.add_edges_from(Medges)
lab = {}; iscut = True
for r0 in reps:
    if r0 in lab: continue
    lab[r0] = 0; stack = [r0]
    while stack:
        p = stack.pop()
        for q in Mg[p]:
            t = lab[p] ^ int(frozenset((p, q)) in Q)
            if q not in lab: lab[q] = t; stack.append(q)
            elif lab[q] != t: iscut = False
print('(4) |E(M)| =', len(Medges), ' Q =', sorted(tuple(sorted(e)) for e in Q), ' Q is a cut:', iscut)
assert not iscut

# (5) full diagonal tie
N = len(reps); ridx = {r: i for i, r in enumerate(reps)}
B0 = [[(int(p != q and adj(p, q)) - int(p != tau[q] and adj(p, tau[q]))) for q in reps] for p in reps]
B1 = [[(-B0[ridx[p]][ridx[q]] if (p != q and frozenset((p, q)) in Q) else B0[ridx[p]][ridx[q]]) for q in reps] for p in reps]
mul = lambda P, R: [[sum(P[i][k] * R[k][j] for k in range(N)) for j in range(N)] for i in range(N)]
P0 = [[int(i == j) for j in range(N)] for i in range(N)]; P1 = [r[:] for r in P0]
fails = {}
for k in range(1, 2 * N + 1):
    P0, P1 = mul(P0, B0), mul(P1, B1)
    for i in range(N):
        if P0[i][i] != P1[i][i]: fails.setdefault(reps[i], k)
print('(5) diagonal tie (B^Q)^k_ii = B^k_ii for all reps i and k <= %d (= 2 * #reps; the difference of the two'
      ' diagonal sequences obeys a recurrence of order <= 2 * #reps):' % (2 * N), not fails)
assert not fails

# (6) Q-odd cycles of M of least length and their G-signs at each vertex
import itertools
def odd_cycles(L):
    out = []
    for seq in itertools.permutations(reps, L):
        if seq[0] != min(seq) or seq[1] > seq[-1]: continue
        if all(Madj(seq[t], seq[(t + 1) % L]) for t in range(L)) and \
           sum(frozenset((seq[t], seq[(t + 1) % L])) in Q for t in range(L)) % 2 == 1:
            s = 1
            for t in range(L): s *= (1 if adj(seq[t], seq[(t + 1) % L]) else -1)
            out.append((seq, s))
    return out
for L in (3, 4):
    oc = odd_cycles(L)
    print('(6) Q-odd %d-cycles:' % L, len(oc))
    if oc:
        onc = sorted({v for z, _ in oc for v in z})
        bal = {v: (sum(s == 1 for z, s in oc if v in z), sum(s == -1 for z, s in oc if v in z)) for v in onc}
        print('    (+,-) counts through each rep on one:', bal)
        assert all(p > 0 and q > 0 for p, q in bal.values())
        break

# (7) K = G^Q is not isomorphic to G (canonical forms; also forced by H1 and (4) via the checked normal form)
Dadj = lambda p, q: rep(p) != rep(q) and frozenset((rep(p), rep(q))) in Q
Kadj = lambda p, q: p != q and ((adj(p, q) and not Dadj(p, q)) or (Dadj(p, q) and not adj(p, q)))
K = nx.Graph(); K.add_nodes_from(V); K.add_edges_from((p, q) for p in V for q in V if p < q and Kadj(p, q))
iso = canon(K) == canon(G)
print('(7) K isomorphic to G:', iso)
assert not iso

# (8) same-index cards (K is not required to be card-aligned; reported for honesty)
agree = [v for v in V if canon(K.subgraph([p for p in V if p != v]).copy()) == canon(G.subgraph([p for p in V if p != v]).copy())]
print('(8) same-index cards of K and G that agree:', agree, ' (of %d)' % n)
# decks as multisets
dk = sorted(canon(K.subgraph([p for p in V if p != v]).copy()) for v in V)
dg = sorted(canon(G.subgraph([p for p in V if p != v]).copy()) for v in V)
print('    decks equal as multisets:', dk == dg)
print('ALL CHECKS PASSED')
