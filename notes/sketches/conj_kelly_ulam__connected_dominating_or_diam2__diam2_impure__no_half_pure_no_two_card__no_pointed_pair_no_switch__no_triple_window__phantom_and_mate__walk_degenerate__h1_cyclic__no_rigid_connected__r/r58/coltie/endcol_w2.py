#!/usr/bin/env python3
"""Round 58 coltie: script check, on the ONE witness W2 (round 57, n = 19), of the paper identities behind
the end-degree-coloured tie (handoff section 3).  W2 is NOT hypomorphic to its twist; the identities concern
the twist pair only.  Nothing here is a result.

Notation, X in {G, K}, hole v, g = degree (the same in G and K), t = row of v:
  Nt_X(a,b;m)  = number of walks u_0..u_m in the card X - v with card degrees a at u_0 and b at u_m
  U_X(L; a)    = closed walks v,x,...,v of length L in X whose first vertex x has degree a
  V_X(L; a,b)  = closed walks v,x,...,y,v of length L in X with deg x = a and deg y = b
  J-versions:  U(J_a) = U(a+1) - U(a),  V(J_a,J_b) = V(a+1,b+1) - V(a+1,b) - V(a,b+1) + V(a,b)
Identities (d = value for K minus value for G):
  A:  dNt(a,b;1)        =  dV(3; J_a,J_b)
  B:  sum_b dNt(a,b;2)  = -dU(3; J_a)
  C:  dNt(a,b;2)        =  dV(4; J_a,J_b) - [g_v=b] dU(3;J_a) - [g_v=a] dU(3;J_b)
  D:  sum_b dNt(a,b;3)  = -dU(4; J_a) - deg(v) dU(3; J_a) + [g_v=a] dc3(v)     (c3 = closed 3-walks at v)
On W2 every term of A-D is zero (W2 has no odd cycle in the matching graph and satisfies the end-coloured
tie up to length 4), so a second pair T6 (6 pairs, matching graph with triangles, Q = one edge; NOT in any
class of the project, used only to exercise the algebra) is run as well."""

import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'r57', 'signedspec'))
from profile_lib import *
import numpy as np

def run(name, n, adj, Kl, NP):
    print(name, ": n =", n, " diam G =", diam(adj), " diam Gc =", diam(comp(adj)),
          " H1 rank =", h1_rank(adj), " orbits =", NP + (n - 2 * NP))
    G = np.array(adj, dtype=object); K = np.array(Kl, dtype=object)
    g = [int(sum(r)) for r in adj]
    assert g == [int(sum(r)) for r in Kl]
    D = range(0, n + 2)
    def mpow(X, k):
        R = np.eye(n, dtype=object)
        for _ in range(k): R = R.dot(X)
        return R
    def Nt(X, v, m):
        idx = [x for x in range(n) if x != v]
        C = X[np.ix_(idx, idx)]; dc = [int(sum(C[i])) for i in range(len(idx))]
        P = np.eye(len(idx), dtype=object)
        for _ in range(m): P = P.dot(C)
        out = Counter()
        for i in range(len(idx)):
            for j in range(len(idx)):
                if P[i][j]: out[(dc[i], dc[j])] += int(P[i][j])
        return out
    def U(X, v, L, a):
        P = mpow(X, L - 1)
        return int(sum(X[v][x] * (g[x] == a) * P[x][v] for x in range(n)))
    def V(X, v, L, a, b):
        P = mpow(X, L - 2)
        return int(sum(X[v][x] * (g[x] == a) * P[x][y] * (g[y] == b) * X[y][v]
                       for x in range(n) for y in range(n)))
    ok = {k: True for k in "ABCD"}
    closed_ok = True
    nz = Counter()
    for v in range(n):
        for k in range(1, 8):
            if mpow(G, k)[v][v] != mpow(K, k)[v][v]: closed_ok = False
        dc3 = int(mpow(K, 3)[v][v] - mpow(G, 3)[v][v])
        dU = {L: {a: U(K, v, L, a) - U(G, v, L, a) for a in D} for L in (2, 3, 4)}
        dV = {L: {(a, b): V(K, v, L, a, b) - V(G, v, L, a, b) for a in D for b in D} for L in (3, 4)}
        assert all(x == 0 for x in dU[2].values())
        for L in (3, 4):
            nz["dU%d" % L] += sum(1 for x in dU[L].values() if x)
            nz["dV%d" % L] += sum(1 for x in dV[L].values() if x)
        dUJ = lambda L, a: dU[L].get(a + 1, 0) - dU[L].get(a, 0)
        dVJ = lambda L, a, b: (dV[L].get((a + 1, b + 1), 0) - dV[L].get((a + 1, b), 0)
                               - dV[L].get((a, b + 1), 0) + dV[L].get((a, b), 0))
        dN = {}
        for m in (1, 2, 3):
            x, y = Nt(K, v, m), Nt(G, v, m)
            dN[m] = {w: x[w] - y[w] for w in set(x) | set(y)}
            nz["dN%d" % m] += sum(1 for x in dN[m].values() if x)
        rng = range(0, n)
        for a in rng:
            for b in rng:
                if dN[1].get((a, b), 0) != dVJ(3, a, b): ok["A"] = False
                if dN[2].get((a, b), 0) != (dVJ(4, a, b) - (g[v] == b) * dUJ(3, a)
                                            - (g[v] == a) * dUJ(3, b)): ok["C"] = False
            if sum(dN[2].get((a, b), 0) for b in rng) != -dUJ(3, a): ok["B"] = False
            if sum(dN[3].get((a, b), 0) for b in rng) != (-dUJ(4, a) - g[v] * dUJ(3, a)
                                                          + (g[v] == a) * dc3): ok["D"] = False
    print("  uncoloured closed-walk counts agree at every vertex, k <= 7:", closed_ok)
    print("  identities A, B, C, D hold at all", n, "holes:", ok)
    print("  numbers of non-zero differences (summed over holes):", dict(nz))

H = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]
NP = 8
medges = {(r, 4 + c): H[r][c] for r in range(4) for c in range(4)}
Qp = [(1, 5), (1, 6), (2, 5), (2, 6)]
n, adj = build(NP, medges, 0, 3, 0.5, 0.5)
run("W2", n, adj, twist(adj, NP, Qp), NP)

# W2 only: do the end-coloured card walk counts ever separate the pair?  (two-sided, m <= 9)
# and, for comparison, the fully coloured words of length 3 (round 57: these do separate).
Kl = twist(adj, NP, Qp)
def card_counts(X, v, m):
    idx = [x for x in range(n) if x != v]
    C = np.array([[X[a][b] for b in idx] for a in idx], dtype=object)
    dc = [int(sum(C[i])) for i in range(len(idx))]
    P = np.eye(len(idx), dtype=object)
    for _ in range(m): P = P.dot(C)
    out = Counter()
    for i in range(len(idx)):
        for j in range(len(idx)):
            if P[i][j]: out[(dc[i], dc[j])] += int(P[i][j])
    return out
def card_words3(X, v):
    idx = [x for x in range(n) if x != v]
    C = [[X[a][b] for b in idx] for a in idx]; dc = [sum(r) for r in C]; out = Counter()
    for u1 in range(len(idx)):
        nb = [w for w in range(len(idx)) if C[u1][w]]
        for u0 in nb:
            for u2 in nb: out[(dc[u0], dc[u1], dc[u2])] += 1
    return out
sep_end = {m: sum(1 for v in range(n) if card_counts(adj, v, m) != card_counts(Kl, v, m)) for m in range(1, 10)}
sep_full = sum(1 for v in range(n) if card_words3(adj, v) != card_words3(Kl, v))
print("W2: holes separated by end-coloured card walk counts, by length m:", sep_end)
print("W2: holes separated by fully coloured 3-letter words (middle letter included):", sep_full, "of", n)

rnd = random.Random(58)
NP = 6
medges = {(p, q): rnd.choice((1, -1)) for p in range(NP) for q in range(p + 1, NP) if rnd.random() < 0.6}
n, adj = build(NP, medges, 58, 2, 0.5, 0.5)
e0 = sorted(medges)[0]
print("T6 matching edges:", sorted(medges.items()), " Q =", [e0])
run("T6", n, adj, twist(adj, NP, [e0]), NP)
