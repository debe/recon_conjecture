#!/usr/bin/env python3
"""Round 84, line MARKING: helper library (scripts only; nothing here is a result).

Literal Lean encodings on Fin n (as in r41_cardmap.lean):
  rep v = min v (tau v);  MG = fromRel (i < tau i, j < tau j, G.Adj i j xor G.Adj i (tau j));
  twist Q = G xor (fromEdgeSet Q).comap rep;
  H1 (third conjunct) <=> rank over Q of {walk vectors A^k 1, degree-class indicators} = number of tau-orbits.
"""
import itertools
from fractions import Fraction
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


class TG:
    """graph on range(n) with involutive automorphism tau."""

    def __init__(self, n, edges, tau, names=None):
        self.n = n
        self.E = {frozenset(e) for e in edges}
        self.tau = list(tau)
        self.names = names or [str(v) for v in range(n)]
        assert all(len(e) == 2 for e in self.E)
        assert all(self.tau[self.tau[v]] == v for v in range(n)), "tau not involutive"
        assert all(frozenset((self.tau[a], self.tau[b])) in self.E for a, b in map(tuple, self.E)), "tau not automorphism"
        self.rep = [min(v, self.tau[v]) for v in range(n)]
        self.reps = [v for v in range(n) if v < self.tau[v]]
        self.fixed = [v for v in range(n) if self.tau[v] == v]
        self.orbits = len(self.reps) + len(self.fixed)
        self.medges = [(i, j) for i, j in itertools.combinations(self.reps, 2)
                       if self.adj(i, j) != self.adj(i, self.tau[j])]

    def adj(self, a, b):
        return frozenset((a, b)) in self.E

    def deg(self, v):
        return sum(1 for u in range(self.n) if u != v and self.adj(u, v))

    def graph(self, E=None):
        G = nx.Graph(); G.add_nodes_from(range(self.n)); G.add_edges_from(tuple(e) for e in (self.E if E is None else E))
        return G

    def h1(self):
        n = self.n
        w = [1] * n; vecs = [w]
        for _ in range(n):
            w = [sum(w[q] for q in range(n) if q != p and self.adj(p, q)) for p in range(n)]
            vecs.append(w)
        degs = [self.deg(v) for v in range(n)]
        vecs += [[int(degs[p] == d) for p in range(n)] for d in sorted(set(degs))]
        return rank_q(vecs), self.orbits

    def metric(self):
        G = self.graph(); Gc = nx.complement(G)
        c1, c2 = nx.is_connected(G), nx.is_connected(Gc)
        return (c1, c2, nx.diameter(G) if c1 else None, nx.diameter(Gc) if c2 else None)

    def twist_edges(self, Q):
        Qs = {frozenset(e) for e in Q}
        assert all(tuple(sorted(e)) in self.medges for e in Qs), "Q not inside E(MG)"
        K = set()
        for a, b in itertools.combinations(range(self.n), 2):
            d = self.rep[a] != self.rep[b] and frozenset((self.rep[a], self.rep[b])) in Qs
            if self.adj(a, b) != d:
                K.add(frozenset((a, b)))
        return K

    def is_cut(self, Q):
        Qs = {frozenset(e) for e in Q}
        MG = nx.Graph(); MG.add_nodes_from(self.reps); MG.add_edges_from(self.medges)
        lab = {}
        for r0 in self.reps:
            if r0 in lab:
                continue
            lab[r0] = 0; st = [r0]
            while st:
                a = st.pop()
                for b in MG[a]:
                    t = lab[a] ^ (frozenset((a, b)) in Qs)
                    if b not in lab:
                        lab[b] = t; st.append(b)
                    elif lab[b] != t:
                        return False
        return True

    def card_maps(self, Q, x, limit=None):
        """all isomorphisms K - x -> G - x (K = twist Q), as dicts; up to `limit`."""
        K = self.graph(self.twist_edges(Q)); G = self.graph()
        K.remove_node(x); G.remove_node(x)
        gm = nx.isomorphism.GraphMatcher(K, G)
        out = []
        for m in gm.isomorphisms_iter():
            out.append(dict(m))
            if limit and len(out) >= limit:
                break
        return out

    def blind(self, Q):
        K = self.graph(self.twist_edges(Q)); G = self.graph()
        out = []
        for x in range(self.n):
            K1 = K.copy(); K1.remove_node(x); G1 = G.copy(); G1.remove_node(x)
            if nx.faster_could_be_isomorphic(K1, G1) and nx.is_isomorphic(K1, G1):
                out.append(x)
        return out

    def iso(self, Q):
        return nx.is_isomorphic(self.graph(self.twist_edges(Q)), self.graph())

    def torn(self, g, x):
        """pairs {v, tau v} off the hole pair with g(tau v) != tau g(v)."""
        t = self.tau
        return sorted({self.rep[v] for v in g if v not in (x, t[x]) and t[v] != v and t[v] in g and g[t[v]] != t[g[v]]})

    def orbitwise(self, g):
        return all(g[v] in (v, self.tau[v]) for v in g)


def substitute(T, frame_n, frame_edges, N):
    """G* = frame (on new vertices n..n+frame_n-1, edges frame_edges on 0..frame_n-1) with every vertex of T
    joined to the frame vertices in N.  tau extended by the identity."""
    n = T.n
    E = set(T.E)
    for a, b in frame_edges:
        E.add(frozenset((n + a, n + b)))
    for c in N:
        for v in range(n):
            E.add(frozenset((v, n + c)))
    tau = T.tau + [n + c for c in range(frame_n)]
    return TG(n + frame_n, E, tau, T.names + ['c%d' % c for c in range(frame_n)])
