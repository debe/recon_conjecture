#!/usr/bin/env python3
"""Round 57 signedspec: class-level membership of the two explicit profiles in
   notWD  : some non-cut Q has the signed diagonal tie          (the round-56 remainder hypothesis)
   FC     : every non-cut Q is seen by colour refinement on some card
            (for every non-cut Q some v has card(G^Q, v) and card(G, v) NOT fractionally isomorphic).
Both conditions depend only on the class of Q modulo cuts, so one representative per non-zero class of
the cycle space of M is tested (non-empty subsets of the non-tree edges of a spanning forest).
Two explicit graphs only (W2 = decorated Hadamard K_{4,4}, n = 19; W0 = round-53/54 necklace, n = 21)."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from profile_lib import *

def nontree_edges(NP, medges):
    parent = list(range(NP))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    out = []
    for (p, q) in sorted(medges):
        a, b = find(p), find(q)
        if a == b: out.append((p, q))
        else: parent[a] = b
    return out

def wl1_rounds_iter(M):
    n = len(M); col = [0] * n
    nb = [[w for w in range(n) if M[u][w]] for u in range(n)]
    for _ in range(n):
        col = [hash((col[u], tuple(sorted(col[w] for w in nb[u])))) for u in range(n)]
        yield Counter(col)

def frac_equal(CK, ref):
    for r, h in enumerate(wl1_rounds_iter(CK)):
        if h != ref[r]: return False, r + 1
    return True, None

def run(name, n, adj, NP, medges):
    print(f"== {name}: n = {n}, pairs = {NP}, |E(M)| = {len(medges)}")
    print("   diam G =", diam(adj), " diam G^c =", diam(comp(adj)), "; H1 rank =", h1_rank(adj),
          "of", NP + (n - 2 * NP), "orbits; tau automorphism:", is_aut_tau(adj, NP),
          "; M_tau as intended:", matching_graph(adj, NP) == set(medges))
    nt = nontree_edges(NP, set(medges))
    print(f"   cycle-space dimension = {len(nt)}; non-zero classes of Q modulo cuts = {2 ** len(nt) - 1}")
    B = Bmat(adj, NP)
    ref = [list(wl1_rounds_iter(card(adj, v))) for v in range(n)]
    fixed = set(range(2 * NP, n))
    tied, twins, rounds, nsep = 0, 0, Counter(), Counter()
    for r in range(1, len(nt) + 1):
        for Q in itertools.combinations(nt, r):
            assert not is_cut(NP, set(medges), Q)
            K = twist(adj, NP, Q)
            tie = diag_tie(B, Bmat(K, NP), 2 * NP + 2)
            tied += tie
            sep = 0; first = None
            for v in range(n):
                eq, rd = frac_equal(card(K, v), ref[v])
                if not eq:
                    sep += 1
                    first = rd if first is None else min(first, rd)
            if sep == 0: twins += 1
            if tie:
                rounds[first] += 1; nsep[sep] += 1
    print(f"   classes with the signed diagonal tie (k <= {2 * NP + 2}): {tied}   => notWD: {tied > 0}")
    print(f"   classes with ALL cards fractionally isomorphic (FracTwin): {twins}   => FC: {twins == 0}")
    print(f"   among diagonal-tied classes: earliest separating 1-WL round histogram {sorted(rounds.items(), key=str)};"
          f" number of separated cards histogram {sorted(nsep.items())} (fixed points: {len(fixed)})")

def hadamard():
    H = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]
    NP = 8
    medges = {(r, 4 + c): H[r][c] for r in range(4) for c in range(4)}
    n, adj = build(NP, medges, 0, 3, 0.5, 0.5)
    run("W2 Hadamard K44 (seed 0, nfix 3, pblock 0.5, pfix 0.5)", n, adj, NP, medges)

def necklace():
    L = 3; pairs = {}; idx = 0
    for v in range(L):
        for nm in ("A", "R", "Rp"):
            pairs[(nm, v)] = idx; idx += 1
    NP = idx
    # the round-53 construction draws the decoration in a different order; rebuild it verbatim
    import random
    rnd = random.Random(0); nfix = 3; n = 2 * NP + nfix
    adj = [[0] * n for _ in range(n)]
    def add(a, b): adj[a][b] = adj[b][a] = 1
    medges = {}
    for v in range(L):
        A, R, Rp, A1 = pairs[("A", v)], pairs[("R", v)], pairs[("Rp", v)], pairs[("A", (v + 1) % L)]
        for (p, q, sign) in ((A, R, +1), (R, A1, +1), (Rp, A1, +1), (A, Rp, -1)):
            medges[(min(p, q), max(p, q))] = sign
            if sign > 0: add(2 * p, 2 * q); add(2 * p + 1, 2 * q + 1)
            else:        add(2 * p, 2 * q + 1); add(2 * p + 1, 2 * q)
    for p in range(NP):
        for q in range(p + 1, NP):
            if (p, q) not in medges and rnd.random() < 0.3:
                for a in (2 * p, 2 * p + 1):
                    for b in (2 * q, 2 * q + 1): add(a, b)
    for f in range(2 * NP, n):
        for p in range(NP):
            if rnd.random() < 0.4:
                add(2 * p, f); add(2 * p + 1, f)
        for g in range(2 * NP, f):
            if rnd.random() < 0.5: add(f, g)
    run("W0 necklace l=3 (round-53/54 witness)", n, adj, NP, medges)

hadamard()
necklace()
