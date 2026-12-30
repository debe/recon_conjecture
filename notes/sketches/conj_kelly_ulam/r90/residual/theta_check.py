#!/usr/bin/env python3
"""Round 90 RESIDUAL.  Test of the derived structure (residual.md) on solutions of the card-map system at a fixed
hub size.  Guidance and error check only; the argument for all n is on paper.

Vertices: A+ = 0,1  A- = 2,3  B+ = 4,5  B- = 6,7  hub 8.. .  Card-map system and shape as in ../close/ab_cards.py
(--exotic): at every hole of A u B a bijection f with K(f v, f w) <-> G(v, w), a 4-cycle on the other class whose
square flips the sign, an involution elsewhere, rest of the hole's class sent into the hub.
No corank condition is imposed (if the claim is right, corank two makes the system empty).

For every solution found it checks, label-free:
  S1  all A-holes use the same rotation class on B, all B-holes the same on A; holes of equal sign have equal
      rotations and holes of opposite sign inverse rotations;
  S2  the image 3-sets of all eight holes coincide (F);
  S3  Theta := (a-flip of A that is not the square of the B-hole rotation) x (b-flip of B that is not the square of
      the A-hole rotation) x id_F x (f_x2 f_x1 h_y2 h_y1 on the rest of the hub) is an automorphism of G,
      x1, x2 = the two vertices of A+, y1, y2 = those of B+.
usage: theta_check.py m [--pin] [--dtype] [--max N] [--seconds S] [--seed s]
  --pin    fix the core as derived (F = 8, 9, 10 and the eight maps on A u B u F); a speed-up for larger hubs,
           and a consistency test of the derived formulas (it must stay satisfiable)
  --dtype  require a hub vertex outside F adjacent to exactly 4 and 6 in B (a pair of the other class)
"""
import sys, itertools, random, time, argparse
from pysat.solvers import Cadical153
ap = argparse.ArgumentParser()
ap.add_argument('m', type=int); ap.add_argument('--pin', action='store_true'); ap.add_argument('--dtype', action='store_true')
ap.add_argument('--max', type=int, default=50); ap.add_argument('--seconds', type=float, default=50)
ap.add_argument('--seed', type=int, default=1); ap.add_argument('--show', type=int, default=1)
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
pins = {}
if args.pin:
    pp, q, z = 8, 9, 10
    rho = {4: 5, 5: 6, 6: 7, 7: 4}; sig = {0: 1, 1: 2, 2: 3, 3: 0}
    inv = lambda d: {w: v for v, w in d.items()}
    raw = {0: ({1: pp, 2: z, 3: q}, rho), 1: ({0: pp, 2: q, 3: z}, rho),
           2: ({3: pp, 0: z, 1: q}, inv(rho)), 3: ({2: pp, 0: q, 1: z}, inv(rho)),
           4: ({5: q, 6: z, 7: pp}, sig), 5: ({4: q, 6: pp, 7: z}, sig),
           6: ({7: q, 4: z, 5: pp}, inv(sig)), 7: ({6: q, 4: pp, 5: z}, inv(sig))}
    for h, (s_, rot) in raw.items():
        d = dict(rot); d.update(s_); d.update(inv(s_)); pins[h] = d
P = {}
for h in range(8):
    Vh = [v for v in range(n) if v != h]
    pin = pins.get(h, {})
    free = [v for v in Vh if v not in pin]
    # with a pinned core the map is only unknown on the rest of the hub, where it is an involution
    p = {}
    for v in Vh:
        for w in Vh:
            if v in pin or w in pin: p[v, w] = (pin.get(v) == w) if v in pin else False
            else: p[v, w] = next(cnt)
    P[h] = p
    for v in free:
        add([p[v, w] for w in free]); add([p[w, v] for w in free])
        for w1, w2 in itertools.combinations(free, 2):
            add([-p[v, w1], -p[v, w2]]); add([-p[w1, v], -p[w2, v]])
    for v, w in itertools.combinations(Vh, 2):
        g = G(v, w)
        for v2 in Vh:
            if p[v, v2] is False: continue
            for w2 in Vh:
                if v2 == w2 or p[w, w2] is False: continue
                k = K(v2, w2)
                add([neg(p[v, v2]), neg(p[w, w2]), neg(g), k]); add([neg(p[v, v2]), neg(p[w, w2]), g, neg(k)])
    side, other, sgn = (A, B, b) if h in A else (B, A, a)
    for v in Vh:
        for w in Vh:
            if (v in other) != (w in other): add([neg(p[v, w])])
            if v not in other and w not in other and v < w: add([neg(p[v, w]), p[w, v]]); add([p[v, w], neg(p[w, v])])
    for y in other:
        add([neg(p[y, y])])
        for z_ in other:
            if z_ != y: add([neg(p[y, z_]), neg(p[z_, y])])
            for t in other:
                if sgn[t] == sgn[y] and t != y and z_ != y and z_ != t: add([neg(p[y, z_]), neg(p[z_, t])])
    for v in side:
        if v == h: continue
        for w in Vh:
            if w not in R: add([neg(p[v, w])])
if args.dtype:
    cl = []
    for r in R:
        if r in (8, 9, 10): continue
        t = next(cnt); add([-t, G(r, 4)]); add([-t, G(r, 6)]); add([-t, neg(G(r, 5))]); cl.append(t)
    add(cl)
def check(adj, F_):
    def cls(h):
        side = B if h in A else A
        return frozenset(frozenset((v, F_[h][F_[h][v]])) for v in side)
    S1 = len({cls(h) for h in A}) == 1 and len({cls(h) for h in B}) == 1
    # S4 (reported inside S1): equal sign of the holes -> equal rotation, opposite sign -> inverse rotation
    for side, other, sgn in ((A, B, a), (B, A, b)):
        for h in side:
            for h2 in side:
                for y in other:
                    if sgn[h] == sgn[h2] and F_[h2][y] != F_[h][y]: S1 = False
                    if sgn[h] != sgn[h2] and F_[h2][F_[h][y]] != y: S1 = False
    img = {h: frozenset(F_[h][v] for v in (A if h in A else B) if v != h) for h in range(8)}
    S2 = len(set(img.values())) == 1
    Fset = img[0]
    def other_flip(side, sgn, sq):
        side = list(side)
        for perm in itertools.permutations(side):
            d = dict(zip(side, perm))
            if all(d[d[v]] == v and sgn[d[v]] == -sgn[v] for v in side) and any(d[v] != sq[v] for v in side): return d
    sqB = {v: F_[0][F_[0][v]] for v in B}; sqA = {v: F_[4][F_[4][v]] for v in A}
    th = {}
    th.update(other_flip(A, a, sqA)); th.update(other_flip(B, b, sqB))
    for v in Fset: th[v] = v
    S3 = None
    if S2:
        for w in R:
            if w in Fset: continue
            th[w] = F_[1][F_[0][F_[5][F_[4][w]]]]
        S3 = sorted(th) == list(range(n)) == sorted(th.values()) and all(
            (th[v] in adj[th[u]]) == (v in adj[u]) for u in range(n) for v in range(n) if u != v)
    return S1, S2, S3, th, Fset
def val(x, mod): return x if isinstance(x, bool) else (x in mod)
t0 = time.time(); found = 0; bad = 0; stats = {}; movedhist = {}
print(f'm={m} n={n} pin={args.pin} dtype={args.dtype} vars={next(cnt)-1}', flush=True)
while time.time() - t0 < args.seconds and found < args.max:
    S.set_phases([(v if rng.random() < .5 else -v) for v in gv.values()])
    if not S.solve():
        print('UNSAT (no further solution)' if found else 'UNSAT'); break
    mod = set(l for l in S.get_model() if l > 0)
    adj = [set() for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            if val(G(u, v), mod): adj[u].add(v); adj[v].add(u)
    F_ = {h: {v: w for (v, w), x in P[h].items() if val(x, mod)} for h in range(8)}
    found += 1
    S1, S2, S3, th, Fset = check(adj, F_)
    moved = sum(1 for w in R if w not in Fset and th.get(w, w) != w)
    key = (S1, S2, S3); stats[key] = stats.get(key, 0) + 1; movedhist[moved] = movedhist.get(moved, 0) + 1
    nd = sum(1 for r in R if r not in Fset and len(adj[r] & set(B)) == 2)
    na = sum(1 for r in R if r not in Fset and len(adj[r] & set(A)) == 2)
    if found <= args.show or not (S1 and S2 and S3):
        print(f'solution {found}: S1={S1} S2={S2} S3={S3} F={sorted(Fset)}; hub vertices off F with a pair in B: {nd}, in A: {na}; moved by Theta: {moved}')
        print('   edges', sorted((u, v) for u in range(n) for v in adj[u] if u < v))
        print('   theta', th)
    if not (S1 and S2 and S3): bad += 1
    S.add_clause([(-x if x in mod else x) for x in gv.values()])
print('solutions', found, 'failures', bad, 'histogram of (S1,S2,S3)', stats, 'hub vertices moved by Theta', movedhist, 'time %.1f' % (time.time() - t0))
