#!/usr/bin/env python3
"""Round 85 BLINDLOOP helper: systems of prescribed card maps -> forced edge classes.

A system: n, tau, a set Q of twisted blocks (pairs of reps), a list of matching blocks that must be
matchings, and holes (u, f): f a permutation of range(n) with f[u] = u, meaning
    K.Adj(x, y) <-> G.Adj(f x, f y)   for x, y != u,       K = swap-twist of G on Q.
Edge slots {x, y} of G are merged by a union-find with parity; a contradiction means no graph.
Free classes are then coloured by a seeded draw.  Scripts only; nothing here is a result."""
import itertools, random
from fractions import Fraction

class UF:
    def __init__(s): s.p = {}; s.par = {}
    def find(s, x):
        if x not in s.p: s.p[x] = x; s.par[x] = 0
        path = []
        while s.p[x] != x: path.append(x); x = s.p[x]
        # compress with parity
        for y in reversed(path):
            s.par[y] ^= s.par[s.p[y]] if s.p[y] != x else 0
            s.p[y] = x
        return x
    def parity(s, x):
        r = s.find(x); return s.par[x] if s.p[x] == r and x != r else 0
    def union(s, a, b, d):
        """require colour(a) xor colour(b) = d; False on contradiction"""
        ra, rb = s.find(a), s.find(b); pa, pb = s.parity(a), s.parity(b)
        if ra == rb: return (pa ^ pb) == d
        s.p[ra] = rb; s.par[ra] = pa ^ pb ^ d; return True

class System:
    def __init__(s, n, tau, Q=(), names=None):
        s.n = n; s.tau = list(tau); s.names = names or [str(v) for v in range(n)]
        s.rep = [min(v, s.tau[v]) for v in range(n)]
        s.Q = {frozenset(e) for e in Q}
        s.uf = UF(); s.ok = True; s.holes = []
        for x, y in itertools.combinations(range(n), 2):
            s.eq((x, y), (s.tau[x], s.tau[y]))
    def slot(s, x, y): return (x, y) if x < y else (y, x)
    def eq(s, e1, e2, d=0):
        if e1[0] == e1[1] or e2[0] == e2[1]:
            if not (e1[0] == e1[1] and e2[0] == e2[1]): s.ok = False
            return
        if not s.uf.union(s.slot(*e1), s.slot(*e2), d): s.ok = False
    def tw(s, x, y):
        return s.rep[x] != s.rep[y] and frozenset((s.rep[x], s.rep[y])) in s.Q
    def hole(s, u, f):
        """f: K - u -> G - u"""
        assert f[u] == u and sorted(f) == list(range(s.n))
        s.holes.append((u, list(f)))
        for x, y in itertools.combinations(range(s.n), 2):
            if x == u or y == u: continue
            y2 = s.tau[y] if s.tw(x, y) else y        # K(x,y) = G(x, y2)
            s.eq((x, y2), (f[x], f[y]))
    def matching(s, x, y):
        """the block of x and y is a perfect matching"""
        s.eq((x, y), (x, s.tau[y]), 1)
    def classes(s):
        cl = {}
        for x, y in itertools.combinations(range(s.n), 2):
            cl.setdefault(s.uf.find((x, y)), []).append((x, y))
        return cl
    def colour(s, rng, fixed=None):
        """random graph in the system; `fixed` maps slots to 0/1"""
        col = {}
        if fixed:
            for e, v in fixed.items():
                e = s.slot(*e); r = s.uf.find(e); c = v ^ s.uf.parity(e)
                if col.setdefault(r, c) != c: return None
        E = set()
        for x, y in itertools.combinations(range(s.n), 2):
            r = s.uf.find((x, y))
            if r not in col: col[r] = rng.randrange(2)
            if col[r] ^ s.uf.parity((x, y)): E.add(frozenset((x, y)))
        return E

def walk_profile(n, E, steps=None):
    adj = [[] for _ in range(n)]
    for e in E:
        a, b = tuple(e); adj[a].append(b); adj[b].append(a)
    w = [1] * n; prof = [[len(adj[v])] for v in range(n)]
    for _ in range(steps or n):
        w = [sum(w[q] for q in adj[p]) for p in range(n)]
        for v in range(n): prof[v].append(w[v])
    return [tuple(p) for p in prof]

def parse_sys(line):
    head, *hs = line.strip().split(' | ')
    kv = dict(t.split('=') for t in head.split()[1:])
    n, I, F = int(kv['n']), int(kv['I']), int(kv['F'])
    holes = []
    for h in hs:
        a, b = h.split(':'); u = int(a.split()[1]); holes.append((u, [int(t) for t in b.split()]))
    tau = list(range(n))
    for i in range(I): tau[2 * i], tau[2 * i + 1] = 2 * i + 1, 2 * i
    return n, I, F, tau, holes
