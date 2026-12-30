#!/usr/bin/env python3
"""Round 85 BLINDLOOP.  Designed structure D5 (not a search over graphs): two blind pairs joined by the
only twisted block, on a closed walk of length 5 of the matching graph.

Group: Z3 x Z3 = <phi> x <psi>, inverted by tau.  Vertex orbits are points, phi-lines and psi-lines only
(no orbit is moved freely by both; see blindloop.md, flow criterion).
  pair 0 = {0,1} = {tau a, a}, psi-line (0 1 f');     pair 1 = {2,3} = {tau c, c}, phi-line (2 3 f)
  psi-lines L = (4 6 8), tau L = (5 9 7)   [pairs {4,5},{6,7},{8,9}]
  phi-lines L' = (10 12 14), tau L' = (11 15 13)   [pairs {10,11},{12,13},{14,15}]
  point pairs {16,17}, {18,19};  fixed vertices f', f and `extra` more.
G_del is any graph invariant under phi, psi, tau with no edge between pair 0 and pair 1;
G = G_del + {a c, tau a tau c},  K = G_del + {a tau c, tau a c}.  Then phi is a card map at tau a and
psi is a card map at tau c by construction.  Closed walk: P0 - {6,7} - {16,17} - {12,13} - P1 - P0.
The seeded draw only chooses the free edge classes; it is kept when H1 and the degree window hold.
usage: design5.py [extra fixed vertices=3] [seeds=400]"""
import sys, random, itertools
from bl import System
P = 1000003
def rank_mod(rows):
    rows = [r[:] for r in rows]; rk = 0; m = len(rows[0]) if rows else 0
    for c in range(m):
        p = next((i for i in range(rk, len(rows)) if rows[i][c] % P), None)
        if p is None: continue
        rows[rk], rows[p] = rows[p], rows[rk]; iv = pow(rows[rk][c], P - 2, P)
        for i in range(rk + 1, len(rows)):
            if rows[i][c] % P:
                f = rows[i][c] * iv % P
                rows[i] = [(x - f * y) % P for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk
def h1_defect(n, tau, adj):
    orbs = sorted({min(v, tau[v]) for v in range(n)})
    rows = []; w = [1] * n
    for _ in range(len(orbs)):
        rows.append([w[o] % P for o in orbs])
        w = [sum(w[q] for q in range(n) if adj[p][q]) % P for p in range(n)]
    deg = [sum(r) for r in adj]
    for d in set(deg): rows.append([int(deg[o] == d) for o in orbs])
    return len(orbs) - rank_mod(rows)
extra = int(sys.argv[1]) if len(sys.argv) > 1 else 3
seeds = int(sys.argv[2]) if len(sys.argv) > 2 else 400
NP = 10; fp, f = 2 * NP, 2 * NP + 1; n = 2 * NP + 2 + extra
tau = list(range(n))
for i in range(NP): tau[2 * i], tau[2 * i + 1] = 2 * i + 1, 2 * i
def perm(cycles):
    p = list(range(n))
    for c in cycles:
        for i, v in enumerate(c): p[v] = c[(i + 1) % len(c)]
    return p
phi = perm([(2, 3, f), (10, 12, 14), (11, 15, 13)])
psi = perm([(0, 1, fp), (4, 6, 8), (5, 9, 7)])
conj = lambda g: [tau[g[tau[v]]] for v in range(n)]
S = System(n, tau, Q=[(0, 2)])
S.hole(0, phi); S.hole(1, conj(phi)); S.hole(2, psi); S.hole(3, conj(psi))
walk = [(1, 3), (1, 6), (6, 16), (16, 12), (12, 3)]
for x, y in walk: S.matching(x, y)
print('consistent:', S.ok, ' n =', n, ' free classes =', len(S.classes()))
if not S.ok: sys.exit()
best = None
for seed in range(seeds):
    rng = random.Random(seed)
    E = S.colour(rng)
    adj = [[int(frozenset((x, y)) in E) for y in range(n)] for x in range(n)]
    deg = [sum(r) for r in adj]
    d = h1_defect(n, tau, adj)
    if best is None or d < best[0]: best = (d, seed)
    if d == 0 and min(deg) >= 2 and max(deg) <= n - 3:
        print('H1 and degree window at seed', seed)
        print('n', n); print('tau', ' '.join(map(str, tau)))
        print('edges', ' '.join(f'{x}-{y}' for x in range(n) for y in range(x + 1, n) if adj[x][y]))
        break
else:
    print('no H1 draw; least defect', best)
