#!/usr/bin/env python3
"""Round 90 CLOSE, residual p = q = 2.  Designed-witness search, not an enumeration of graphs.

Vertices: A+ = 0,1  A- = 2,3  B+ = 4,5  B- = 6,7  hub R = 8..8+m-1.
G: A+B- and A-B+ complete, A+B+ and A-B- empty.  K: the opposite.  Elsewhere K = G (unknowns).
Constraints: span(a, b) is A_G-invariant (balance at every hub vertex, regular pattern inside A and inside B),
and for every hole h in A u B a bijection f_h of V - h with K(f v, f w) <-> G(v, w).
With --exotic the necessary shape derived on paper for corank two is imposed too (it only removes solutions):
  hole in A: f is a 4-cycle on B whose square flips b, an involution elsewhere, and sends A - h into R; dually in B.
Each solution is tested for walk corank (mod a 61-bit prime).  Needs python-sat.

usage: ab_cards.py m [--exotic] [--seconds S] [--max N] [--seed s] [--want-corank c]
"""
import sys, itertools, random, time, argparse
from pysat.solvers import Cadical153

ap = argparse.ArgumentParser()
ap.add_argument('m', type=int); ap.add_argument('--exotic', action='store_true')
ap.add_argument('--seconds', type=float, default=50); ap.add_argument('--max', type=int, default=200)
ap.add_argument('--seed', type=int, default=1); ap.add_argument('--want-corank', type=int, default=2)
ap.add_argument('--cegar', action='store_true', help='forbid every automorphism seen, so only asymmetric solutions survive'); ap.add_argument('--noflip', action='store_true', help='forbid the four double flips (sign change on A and on B, hub fixed) as automorphisms'); ap.add_argument('--force', default='', help='semicolon list of clauses; a clause is a comma list of h:v:w (f_h(v)=w) or -h:v:w'); ap.add_argument('--pinA', default=''); ap.add_argument('--pinB', default=''); ap.add_argument('--quiet', action='store_true')
ap.add_argument('--holes', default='01234567'); ap.add_argument('--split', action='store_true', help='holes 0 and 4: hub vertex 8 is an image of A at hole 0 but not of B at hole 4')
args = ap.parse_args()
m = args.m; n = 8 + m; rng = random.Random(args.seed)
a = [1, 1, -1, -1] + [0] * (n - 4); b = [0] * 4 + [1, 1, -1, -1] + [0] * m
A = range(0, 4); B = range(4, 8); R = range(8, n)
cnt = itertools.count(1)
gv = {}
def sw(u, v): return a[u] * b[v] + b[u] * a[v]
def G(u, v):
    """literal of G(u,v): int var, or True/False."""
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
    """allow only the 0/1 assignments of vars_ accepted by ok."""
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
    if args.exotic:
        side, other, sgn = (A, B, b) if h in A else (B, A, a)
        for v in Vh:
            for w in Vh:
                if (v in other) != (w in other): add([-p[v, w]])            # other side is kept setwise
                if v not in other and w not in other and v < w: add([-p[v, w], p[w, v]]); add([p[v, w], -p[w, v]])
        for y in other:
            add([-p[y, y]])
            for z in other:
                if z != y: add([-p[y, z], -p[z, y]])                           # no 2-cycles: a 4-cycle
                for t in other:
                    if sgn[t] == sgn[y] and t != y and z != y and z != t: add([-p[y, z], -p[z, t]])   # square flips sign
        for v in side:
            if v == h: continue
            for w in Vh:
                if w not in R: add([-p[v, w]])                                  # rest of the hole's side goes into the hub
if args.split:
    add([P[0][1, 8]])
    for w in B:
        if w != 4: add([-P[4][w, 8]])
for h in holes:
    pin = args.pinA if h in A else args.pinB
    if pin:
        tgt = [int(t) for t in pin.split(',')]
        for v in (A if h in A else B):
            if v != h: add([P[h][v, w] for w in tgt])
for cl in [c for c in args.force.split(';') if c]:
    lits = []
    for t in cl.split(','):
        sgn = -1 if t.startswith('-') else 1; h, v, w = [int(z) for z in t.lstrip('-').split(':')]
        lits.append(sgn * P[h][v, w])
    add(lits)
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
if args.noflip:
    for ta in ({0: 2, 2: 0, 1: 3, 3: 1}, {0: 3, 3: 0, 1: 2, 2: 1}):
        for tb in ({4: 6, 6: 4, 5: 7, 7: 5}, {4: 7, 7: 4, 5: 6, 6: 5}):
            pi = {v: v for v in range(n)}; pi.update(ta); pi.update(tb); forbid_aut(pi)
Pm = (1 << 61) - 1
def rank(M):
    M = [r[:] for r in M]; r = 0
    for c in range(len(M[0])):
        pv = next((i for i in range(r, len(M)) if M[i][c] % Pm), None)
        if pv is None: continue
        M[r], M[pv] = M[pv], M[r]; inv = pow(M[r][c], -1, Pm); M[r] = [x * inv % Pm for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]: f = M[i][c]; M[i] = [(x - f * y) % Pm for x, y in zip(M[i], M[r])]
        r += 1
    return r
def corank(adj):
    w = [1] * n; rows = []
    for _ in range(n): rows.append(w); w = [sum(w[u] for u in adj[v]) % Pm for v in range(n)]
    return n - rank(rows)
t0 = time.time(); found = 0; hist = {}
print(f'm={m} n={n} exotic={args.exotic} vars={next(cnt)-1} clauses={S.nof_clauses()}', flush=True)
while time.time() - t0 < args.seconds and found < args.max:
    S.set_phases([(v if rng.random() < .5 else -v) for v in gv.values()])
    if not S.solve():
        print('UNSAT (no further solution)' if found else 'UNSAT'); break
    mod = set(l for l in S.get_model() if l > 0)
    edges = [(u, v) for u in range(n) for v in range(u + 1, n)
             if (G(u, v) is True) or (not isinstance(G(u, v), bool) and G(u, v) in mod)]
    adj = [[] for _ in range(n)]
    for u, v in edges: adj[u].append(v); adj[v].append(u)
    c = corank(adj); hist[c] = hist.get(c, 0) + 1; found += 1
    if c == args.want_corank:
        print('HIT corank', c, 'edges', edges, flush=True)
        for h in ([] if args.quiet else holes):
            print('  f_%d:' % h, {v: w for (v, w), x in P[h].items() if x in mod})
    S.add_clause([(-x if x in mod else x) for x in gv.values()])
    if args.cegar:
        import networkx as nx
        from networkx.algorithms.isomorphism import GraphMatcher
        H = nx.Graph(); H.add_nodes_from(range(n)); H.add_edges_from(edges)
        na = 0
        for _, pi in zip(range(400), GraphMatcher(H, H).isomorphisms_iter()):
            if all(pi[v] == v for v in range(n)): continue
            na += 1; D = []
            for u in range(n):
                for v in range(u + 1, n):
                    g1, g2 = G(u, v), G(pi[u], pi[v])
                    if g1 is g2 or g1 == g2: continue
                    if isinstance(g1, bool) and isinstance(g2, bool): D = None; break
                    d = next(cnt); D.append(d)
                    if isinstance(g1, bool): g1, g2 = g2, g1
                    if isinstance(g2, bool): add([-d, (-g1 if g2 else g1)])
                    else: add([-d, g1, g2]); add([-d, -g1, -g2])
                if D is None: break
            if D is not None: add(D)
        nauts = globals().setdefault('NA', {}); nauts[na] = nauts.get(na, 0) + 1
        if na == 0:
            prof = {}
            w = [1] * n; cols = [[] for _ in range(n)]
            for _ in range(n):
                for v in range(n): cols[v].append(w[v])
                w = [sum(w[u] for u in adj[v]) for v in range(n)]
            for v in range(n): prof.setdefault(tuple(cols[v]), []).append(v)
            print('ASYM corank', c, 'ties', [t for t in prof.values() if len(t) > 1], 'edges', edges, flush=True)
print('aut-count histogram', globals().get('NA'))
print('solutions', found, 'corank histogram', dict(sorted(hist.items())), 'time %.1f' % (time.time() - t0))
