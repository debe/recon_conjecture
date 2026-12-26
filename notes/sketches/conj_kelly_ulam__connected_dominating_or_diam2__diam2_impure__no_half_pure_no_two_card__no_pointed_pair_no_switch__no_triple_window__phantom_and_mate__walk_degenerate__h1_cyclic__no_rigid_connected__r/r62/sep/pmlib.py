#!/usr/bin/env python3
"""Round 61 helper library (scripts only; nothing here is a result).

Literal Lean encodings on Fin n:
  rep v = min v (tau v);  MG = fromRel (i < tau i, j < tau j, G.Adj i j xor G.Adj i (tau j));
  TW G tau Q = G xor (fromEdgeSet Q).comap rep;
  B_ab = [a~b] - [a~tau b] on representatives (diagonal -[a~tau a]), 0 elsewhere;
  H1 part 3 in exact nullspace form over Q (integral and rational forms agree after scaling);
  KrylovBound G r <=> rank(wv_0..wv_{r-1}) = rank(all wv).
"""
import itertools
from fractions import Fraction
import numpy as np
import networkx as nx


def rank_q(rows):
    rows = [[Fraction(int(x)) for x in r] for r in rows]
    rk = 0
    if not rows:
        return 0
    for col in range(len(rows[0])):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][col] != 0:
                f = rows[i][col] / rows[rk][col]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk


class Prof:
    def __init__(self, n, A, tau):
        self.n = n
        self.A = np.array(A, dtype=object)
        self.tau = list(tau)
        A_ = self.A
        assert all((A_[i, j] == A_[j, i]) for i in range(n) for j in range(n)) and not any(A_[i, i] for i in range(n))
        assert all(tau[tau[v]] == v for v in range(n))
        assert all(A_[tau[x], tau[y]] == A_[x, y] for x in range(n) for y in range(n))
        self.deg = [int(sum(A_[x])) for x in range(n)]
        self.degvals = sorted(set(self.deg))
        self.D = len(self.degvals)
        self.reps = [v for v in range(n) if v < tau[v]]
        self.p = len(self.reps)
        self.fixed = [v for v in range(n) if tau[v] == v]
        w = [np.array([1] * n, dtype=object)]
        for _ in range(n + 1):
            w.append(A_.dot(w[-1]))
        self.wv = w
        self.kry = rank_q([list(x) for x in w])
        self.r = next(r for r in range(1, n + 3) if rank_q([list(x) for x in w[:r]]) == self.kry)
        self.inds = [np.array([1 if self.deg[x] == d else 0 for x in range(n)], dtype=object) for d in self.degvals]
        self.rankW = rank_q([list(x) for x in w] + [list(x) for x in self.inds])
        # all generators are tau-invariant, so W <= Sym; H1 (annihilator of W inside the antisymmetric vectors)
        # <=> W = Sym <=> rank W = number of orbits.
        self.orbits = n - self.p
        self.H1 = (self.rankW == self.orbits)
        self.M = max(self.r, self.D)
        self.medges = [(a, b) for a, b in itertools.combinations(self.reps, 2) if A_[a, b] != A_[a, tau[b]]]
        self.MG = nx.Graph(); self.MG.add_nodes_from(self.reps); self.MG.add_edges_from(self.medges)
        B = np.zeros((n, n), dtype=object)
        for a in self.reps:
            for b in self.reps:
                B[a, b] = int(A_[a, b]) - int(A_[a, tau[b]])
        self.B = B

    def graph(self):
        return nx.from_numpy_array(np.array(self.A, dtype=int))

    def metric(self):
        G = self.graph(); Gc = nx.complement(G)
        c1, c2 = nx.is_connected(G), nx.is_connected(Gc)
        return c1, c2, (nx.diameter(G) if c1 else None), (nx.diameter(Gc) if c2 else None)

    def is_cut(self, Q):
        Q = {frozenset(e) for e in Q}
        lab = {}
        for r0 in self.reps:
            if r0 in lab:
                continue
            lab[r0] = 0; st = [r0]
            while st:
                a = st.pop()
                for b in self.MG[a]:
                    t = lab[a] ^ (frozenset((a, b)) in Q)
                    if b not in lab:
                        lab[b] = t; st.append(b)
                    elif lab[b] != t:
                        return False
        return True

    def BQ(self, Q):
        X = self.B.copy()
        for a, b in Q:
            X[a, b] *= -1; X[b, a] *= -1
        return X

    def twist(self, Q):
        Qs = {frozenset(e) for e in Q}
        n, tau = self.n, self.tau
        K = self.A.copy()
        rep = [min(v, tau[v]) for v in range(n)]
        for x in range(n):
            for y in range(n):
                if rep[x] != rep[y] and frozenset((rep[x], rep[y])) in Qs:
                    K[x, y] = 1 - K[x, y]
        return K

    def diag_tie(self, Q, kmax=None):
        """first k <= kmax with diag((B^Q)^k) != diag(B^k), or None (kmax default 2n+1)."""
        n = self.n
        kmax = kmax or 2 * n + 1
        X = self.BQ(Q); P0 = np.identity(n, dtype=object); P1 = np.identity(n, dtype=object)
        for k in range(1, kmax + 1):
            P0 = P0.dot(self.B); P1 = P1.dot(X)
            if any(P0[i, i] != P1[i, i] for i in range(n)):
                return k
        return None

    def odd_girth(self, Q):
        """length of a shortest Q-odd cycle of MG (None if Q is a cut): BFS in the signed double cover."""
        Qs = {frozenset(e) for e in Q}
        best = None
        for s in self.reps:
            dist = {(s, 0): 0}; fr = [(s, 0)]
            while fr:
                nf = []
                for (a, t) in fr:
                    for b in self.MG[a]:
                        st = (b, t ^ (frozenset((a, b)) in Qs))
                        if st not in dist:
                            dist[st] = dist[(a, t)] + 1; nf.append(st)
                fr = nf
            if (s, 1) in dist and (best is None or dist[(s, 1)] < best):
                best = dist[(s, 1)]
        return best


def cw_diag(Amat, colours):
    """diagonal of A * diag(x1) * A * ... * diag(xL) * A (the Lean `cw A [x1..xL] v v`)."""
    P = Amat.copy()
    for x in colours:
        P = (P * np.array(x, dtype=object)[None, :]).dot(Amat)
    return [P[i, i] for i in range(len(Amat))]


def cr_colours(A1, A2):
    """colour refinement on the disjoint union; returns the two colour lists."""
    m = len(A1)
    nb = [[j for j in range(m) if A1[i][j]] for i in range(m)] + [[m + j for j in range(m) if A2[i][j]] for i in range(m)]
    col = [0] * (2 * m)
    while True:
        sig = [(col[u], tuple(sorted(col[w] for w in nb[u]))) for u in range(2 * m)]
        keys = {s: i for i, s in enumerate(sorted(set(sig)))}
        new = [keys[s] for s in sig]
        if len(set(new)) == len(set(col)):
            break
        col = new
    return col[:m], col[m:]


def card_frac_separated(P, Q):
    """vertices v with G - v and TW - v NOT fractionally isomorphic (colour refinement, Tinhofer; UNVERIFIED equivalence)."""
    from collections import Counter
    K = P.twist(Q); n = P.n; out = []
    for v in range(n):
        keep = [x for x in range(n) if x != v]
        A1 = [[int(P.A[a, b]) for b in keep] for a in keep]
        A2 = [[int(K[a, b]) for b in keep] for a in keep]
        c1, c2 = cr_colours(A1, A2)
        if Counter(c1) != Counter(c2):
            out.append(v)
    return out
