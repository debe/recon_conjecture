#!/usr/bin/env python3
"""Round 90 RESIDUAL.  Guidance only: solutions of the card-map system at a fixed hub size, with hub types.

Vertices: A+ = 0,1  A- = 2,3  B+ = 4,5  B- = 6,7  hub 8.. .  Encoding copied from ../close/ab_cards.py
(shape constraints at the chosen holes), plus printing of types and automorphisms.
usage: explore.py m [--holes 01234567] [--max N] [--seconds S] [--asym] [--seed s]
  --asym : forbid every automorphism found (CEGAR), keep going
"""
import sys, itertools, random, time, argparse
from pysat.solvers import Cadical153
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
ap = argparse.ArgumentParser()
ap.add_argument('m', type=int); ap.add_argument('--holes', default='01234567')
ap.add_argument('--max', type=int, default=20); ap.add_argument('--seconds', type=float, default=50)
ap.add_argument('--asym', action='store_true'); ap.add_argument('--seed', type=int, default=1)
ap.add_argument('--quiet', action='store_true')
args = ap.parse_args()
m = args.m; n = 8 + m; rng = random.Random(args.seed)
a = [1, 1, -1, -1] + [0] * (n - 4); b = [0] * 4 + [1, 1, -1, -1] + [0] * m
A = range(0, 4); B = range(4, 8); R = range(8, n)
cnt = itertools.count(1); gv = {}
def sw(u, v): return a[u] * b[v] + b[u] * a[v]
def G(u, v):
    if u > v: u, v = v, u
    s = sw(u, v)
    if s: return s == -1
    if (u, v) not in gv: gv[u, v] = next(cnt)
    return gv[u, v]
def K(u, v):
    s = sw(u, v)
    return (s == 1) if s else G(u, v)
S = Cadical153()
def add(cl):
    out = []
    for l in cl:
        if l is True: return
        if l is False: continue
        out.append(l)
    S.add_clause(out)
def neg(l): return (not l) if isinstance(l, bool) else -l
for u in range(n):
    for v in range(u + 1, n): G(u, v)
def only(vars_, ok):
    for bits in itertools.product((0, 1), repeat=len(vars_)):
        if not ok(bits): add([(-x if t else x) for x, t in zip(vars_, bits)])
for r in R:
    only([G(r, x) for x in A], lambda t: t[0] + t[1] == t[2] + t[3])
    only([G(r, y) for y in B], lambda t: t[0] + t[1] == t[2] + t[3])
def inner(X):
    p0, p1, m0, m1 = X
    E = [(p0, p1), (m0, m1), (p0, m0), (p0, m1), (p1, m0), (p1, m1)]
    def ok(t):
        if t[0] != t[1]: return False
        return t[2] + t[3] == t[4] + t[5] == t[2] + t[4] == t[3] + t[5]
    only([G(u, v) for u, v in E], ok)
inner(list(A)); inner(list(B))
P = {}
holes = [int(c) for c in args.holes]
for h in holes:
    Vh = [v for v in range(n) if v != h]
    p = {(v, w): next(cnt) for v in Vh for w in Vh}; P[h] = p
    for v in Vh:
        add([p[v, w] for w in Vh]); add([p[w, v] for w in Vh])
        for w1, w2 in itertools.combinations(Vh, 2):
            add([-p[v, w1], -p[v, w2]]); add([-p[w1, v], -p[w2, v]])
    for v, w in itertools.combinations(Vh, 2):
        g = G(v, w)
        for v2 in Vh:
            for w2 in Vh:
                if v2 == w2: continue
                k = K(v2, w2)
                add([-p[v, v2], -p[w, w2], neg(g), k]); add([-p[v, v2], -p[w, w2], g, neg(k)])
    side, other, sgn = (A, B, b) if h in A else (B, A, a)
    for v in Vh:
        for w in Vh:
            if (v in other) != (w in other): add([-p[v, w]])
            if v not in other and w not in other and v < w: add([-p[v, w], p[w, v]]); add([p[v, w], -p[w, v]])
    for y in other:
        add([-p[y, y]])
        for z in other:
            if z != y: add([-p[y, z], -p[z, y]])
            for t in other:
                if sgn[t] == sgn[y] and t != y and z != y and z != t: add([-p[y, z], -p[z, t]])
    for v in side:
        if v == h: continue
        for w in Vh:
            if w not in R: add([-p[v, w]])
def forbid_aut(pi):
    D = []
    for u in range(n):
        for v in range(u + 1, n):
            g1, g2 = G(u, v), G(pi[u], pi[v])
            if g1 is g2 or g1 == g2: continue
            if isinstance(g1, bool) and isinstance(g2, bool): return
            d = next(cnt); D.append(d)
            if isinstance(g1, bool): g1, g2 = g2, g1
            if isinstance(g2, bool): add([-d, (-g1 if g2 else g1)])
            else: add([-d, g1, g2]); add([-d, -g1, -g2])
    add(D)
def typ(S4, base):
    S4 = tuple(sorted(x - base for x in S4))
    return {(): '0', (0, 1, 2, 3): 'F', (0, 3): 'c+', (1, 2): 'c-', (0, 2): 'd+', (1, 3): 'd-',
            (0, 1): 'b+', (2, 3): 'b-'}.get(S4, str(S4))
def cyc(pi):
    seen = set(); out = []
    for v in sorted(pi):
        if v in seen or pi[v] == v: continue
        c = [v]; seen.add(v); w = pi[v]
        while w != v: c.append(w); seen.add(w); w = pi[w]
        out.append('(' + ' '.join(map(str, c)) + ')')
    return ''.join(out) or 'id'
t0 = time.time(); found = 0
print(f'm={m} n={n} holes={holes} vars={next(cnt)-1}', flush=True)
while time.time() - t0 < args.seconds and found < args.max:
    S.set_phases([(v if rng.random() < .5 else -v) for v in gv.values()])
    if not S.solve():
        print('UNSAT (no further solution)' if found else 'UNSAT'); break
    mod = set(l for l in S.get_model() if l > 0)
    edges = [(u, v) for u in range(n) for v in range(u + 1, n)
             if (G(u, v) is True) or (not isinstance(G(u, v), bool) and G(u, v) in mod)]
    H = nx.Graph(); H.add_nodes_from(range(n)); H.add_edges_from(edges)
    found += 1
    auts = []
    for _, pi in zip(range(300), GraphMatcher(H, H).isomorphisms_iter()):
        if any(pi[v] != v for v in range(n)): auts.append(pi)
    print(f'--- solution {found}: |Aut|-1 >= {len(auts)}')
    if not args.quiet:
        print('  G[A]:', [e for e in edges if e[1] < 4], ' G[B]:', [e for e in edges if 4 <= e[0] and e[1] < 8])
        for r in R:
            print(f'  hub {r}: A-type {typ([x for x in A if H.has_edge(r, x)], 0):3s} B-type {typ([y for y in B if H.has_edge(r, y)], 4):3s} hub-nbrs {[s for s in R if H.has_edge(r, s)]}')
        for h in holes:
            print(f'  f_{h}:', cyc({v: w for (v, w), x in P[h].items() if x in mod}))
        for pi in auts[:8]: print('  aut:', cyc(pi))
    S.add_clause([(-x if x in mod else x) for x in gv.values()])
    if args.asym:
        for pi in auts: forbid_aut(pi)
print('solutions', found, 'time %.1f' % (time.time() - t0))
