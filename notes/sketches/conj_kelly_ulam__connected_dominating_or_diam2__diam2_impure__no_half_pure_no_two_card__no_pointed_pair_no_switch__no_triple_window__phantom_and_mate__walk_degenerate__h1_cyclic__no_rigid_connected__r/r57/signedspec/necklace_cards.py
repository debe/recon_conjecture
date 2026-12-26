#!/usr/bin/env python3
"""Round 57, line signedspec: which card invariants see [Q] on the ONE round-53/54 witness
(decorated CFI necklace, l = 3, n = 21, seed 0).  One explicit pair (G, K = G^Q); no enumeration.

Checks:
  0. metric clauses of the leaf: diam G <= 2, diam G^c <= 2, both connected (r57 mandatory check);
  1. H1 (rank of walk vectors + degree indicators = number of tau-orbits);
  2. per vertex v: multiset over u != v of the card walk labels
        (k -> walks of length k from u in card, k -> closed walks of length k at u in card), k <= 2n
     for K - v versus G - v        [the nested depth-2 walk deck];
  3. per v: 1-WL (colour refinement) stable colour histogram of K - v versus G - v, canonical colours;
  4. per v: 2-WL (classical 2-dim WL on ordered pairs) histogram of K - v versus G - v;
  5. per v: isomorphism K - v ~ G - v (networkx VF2).
"""
import itertools, random, sys
from collections import Counter
import networkx as nx

L = 3
pairs = {}
idx = 0
for v in range(L):
    for nm in ("A", "R", "Rp"):
        pairs[(nm, v)] = idx; idx += 1
NP = idx
def vs(p): return (2 * p, 2 * p + 1)

def build(seed, nfix=3):
    rnd = random.Random(seed)
    n = 2 * NP + nfix
    adj = [[0] * n for _ in range(n)]
    def add(a, b): adj[a][b] = adj[b][a] = 1
    medges = []
    for v in range(L):
        A, R, Rp, A1 = pairs[("A", v)], pairs[("R", v)], pairs[("Rp", v)], pairs[("A", (v + 1) % L)]
        for (p, q, sign) in ((A, R, +1), (R, A1, +1), (Rp, A1, +1), (A, Rp, -1)):
            medges.append((min(p, q), max(p, q)))
            if sign > 0: add(2 * p, 2 * q); add(2 * p + 1, 2 * q + 1)
            else:        add(2 * p, 2 * q + 1); add(2 * p + 1, 2 * q)
    mset = set(medges)
    for p in range(NP):
        for q in range(p + 1, NP):
            if (p, q) not in mset and rnd.random() < 0.3:
                for a in vs(p):
                    for b in vs(q): add(a, b)
    for f in range(2 * NP, n):
        for p in range(NP):
            if rnd.random() < 0.4:
                for a in vs(p): add(a, f)
        for g in range(2 * NP, f):
            if rnd.random() < 0.5: add(f, g)
    return n, adj, mset

def matmul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

def rank_q(rows):
    from fractions import Fraction
    M = [[Fraction(x) for x in r] for r in rows]
    r = 0
    ncol = len(M[0]) if M else 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def diam(adj):
    n = len(adj)
    g = nx.Graph(); g.add_nodes_from(range(n))
    g.add_edges_from((x, y) for x in range(n) for y in range(x) if adj[x][y])
    return nx.diameter(g) if nx.is_connected(g) else None

def card(adj, v):
    keep = [i for i in range(len(adj)) if i != v]
    return keep, [[adj[i][j] for j in keep] for i in keep]

def walk_labels(M, kmax):
    n = len(M)
    P = [[int(i == j) for j in range(n)] for i in range(n)]
    lab = [[] for _ in range(n)]
    for k in range(kmax + 1):
        for u in range(n):
            lab[u].append((sum(P[u]), P[u][u]))
        P = matmul(P, M)
    return [tuple(l) for l in lab]

def wl1(M):
    """canonical colour refinement: colours are nested tuples, so comparable across graphs."""
    n = len(M)
    col = [0] * n
    for _ in range(n):
        new = [(col[u], tuple(sorted(col[w] for w in range(n) if M[u][w]))) for u in range(n)]
        # compress canonically by sorting the distinct signatures
        keys = sorted(set(new))
        # keep signatures themselves (canonical across graphs), but intern for speed via repr order
        col = new
    return Counter(col)

def wl1_rounds(M, rounds):
    n = len(M)
    col = [0] * n
    out = []
    for _ in range(rounds):
        col = [hash((col[u], tuple(sorted(col[w] for w in range(n) if M[u][w])))) for u in range(n)]
        out.append(Counter(col))
    return out

def wl2(M, rounds=None):
    n = len(M)
    col = {(a, b): hash((a == b, M[a][b])) for a in range(n) for b in range(n)}
    for _ in range(rounds or n):
        new = {}
        for a in range(n):
            for b in range(n):
                new[(a, b)] = hash((col[(a, b)], tuple(sorted((col[(a, c)], col[(c, b)]) for c in range(n)))))
        if len(set(new.values())) == len(set(col.values())):
            col = new; break
        col = new
    return Counter(col.values())

def main():
    n, adj, mset = build(0)
    T = lambda x: x ^ 1 if x < 2 * NP else x
    rep = lambda x: min(x, T(x))
    A0, R0, Rp0 = pairs[("A", 0)], pairs[("R", 0)], pairs[("Rp", 0)]
    Qp = {(min(A0, R0), max(A0, R0)), (min(A0, Rp0), max(A0, Rp0))}
    Q = {frozenset((2 * a, 2 * b)) for (a, b) in Qp}
    D = lambda x, y: rep(x) != rep(y) and frozenset((rep(x), rep(y))) in Q
    K = [[(1 - adj[x][y]) if D(x, y) else adj[x][y] for y in range(n)] for x in range(n)]
    comp = lambda B: [[int(x != y and not B[x][y]) for y in range(n)] for x in range(n)]
    print("n =", n)
    print("0. diam G =", diam(adj), " diam G^c =", diam(comp(adj)),
          " diam K =", diam(K), " diam K^c =", diam(comp(K)), " (None = disconnected)")
    # H1
    rows = []
    w = [1] * n
    for k in range(n):
        rows.append(list(w)); w = [sum(adj[x][y] * w[y] for y in range(n)) for x in range(n)]
    degs = [sum(r) for r in adj]
    for d in set(degs): rows.append([int(degs[x] == d) for x in range(n)])
    norb = len({rep(x) for x in range(n)})
    print("1. H1: rank(walk + degree vectors) =", rank_q(rows), " number of tau-orbits =", norb)
    kmax = 2 * n
    res = {"walk": 0, "wl1": 0, "wl2": 0, "iso": 0}
    first_wl1_round = []
    for v in range(n):
        _, CG = card(adj, v); _, CK = card(K, v)
        if Counter(walk_labels(CG, kmax)) == Counter(walk_labels(CK, kmax)): res["walk"] += 1
        rg, rk = wl1_rounds(CG, n), wl1_rounds(CK, n)
        eq = [a == b for a, b in zip(rg, rk)]
        if all(eq): res["wl1"] += 1
        else: first_wl1_round.append(eq.index(False) + 1)
        if wl2(CG) == wl2(CK): res["wl2"] += 1
        g1 = nx.Graph(); g1.add_nodes_from(range(n - 1)); g1.add_edges_from((a, b) for a in range(n - 1) for b in range(a) if CG[a][b])
        g2 = nx.Graph(); g2.add_nodes_from(range(n - 1)); g2.add_edges_from((a, b) for a in range(n - 1) for b in range(a) if CK[a][b])
        if nx.is_isomorphic(g1, g2): res["iso"] += 1
    print(f"2. cards with equal walk-label multisets (walks + closed walks, k <= {kmax}): {res['walk']} of {n}")
    print(f"3. cards with equal 1-WL histograms in every round: {res['wl1']} of {n};"
          f" first separating round (per separated card): {sorted(Counter(first_wl1_round).items())}")
    print(f"4. cards with equal 2-WL histograms: {res['wl2']} of {n}")
    print(f"5. isomorphic cards: {res['iso']} of {n}")

main()
