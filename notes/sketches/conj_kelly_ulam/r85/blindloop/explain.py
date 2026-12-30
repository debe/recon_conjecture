#!/usr/bin/env python3
"""Round 85 BLINDLOOP.  Do the sampled two-adjacent-hole systems fall under the hypotheses of
`mutual_no_common_neighbour` (Lean: lean/Recon/Scratch/r85_blindloop/Mutual.lean)?

usage: explain.py <log with SYS lines> <L> [colourings]
Vertices: pair i = {2i, 2i+1}; hole 0 is vertex 0 (so tau a = 0, a = 1), hole 1 is vertex 2 (tau c = 2,
c = 3); the twisted block is P0P1 and the closed walk is P0 P1 ... P_{L-1}.
For every colouring of a system we test, independently of bl.walk_profile:
  HYP  f fixes 0, 1 and maps one of 2, 3 to the other; h fixes 2, 3 and maps one of 0, 1 to the other;
       f preserves G with the block P0P1 emptied or filled; the same for h;
  CN   some vertex off P0, P1 sees exactly one vertex of P0 and exactly one of P1;
  H1   walk vectors and degree classes span the tau-invariant functions (rank mod a prime).
The Lean theorem says HYP and CN exclude H1.  Script evidence only."""
import sys, random, itertools
from bl import System, parse_sys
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
def h1(n, tau, adj):
    orbs = sorted({min(v, tau[v]) for v in range(n)})
    rows = []; w = [1] * n
    for _ in range(len(orbs)):
        rows.append([w[o] % P for o in orbs])
        w = [sum(w[q] for q in range(n) if adj[p][q]) % P for p in range(n)]
    deg = [sum(r) for r in adj]
    for d in set(deg): rows.append([int(deg[o] == d) for o in orbs])
    return rank_mod(rows) == len(orbs)
def aut(n, adj, f): return all(adj[f[x]][f[y]] == adj[x][y] for x in range(n) for y in range(x))
def block(adj, val):
    B = [r[:] for r in adj]
    for x in (0, 1):
        for y in (2, 3): B[x][y] = B[y][x] = val
    return B
L = int(sys.argv[2]); T = int(sys.argv[3]) if len(sys.argv) > 3 else 60
rng = random.Random(8501); seen = set(); tot = {}
for line in open(sys.argv[1]):
    if not line.startswith('SYS') or line in seen: continue
    seen.add(line)
    n, I, F, tau, holes = parse_sys(line)
    S = System(n, tau, Q=[(0, 2)])
    for u, f in holes: S.hole(u, f)
    for i in range(L): S.matching(2 * i, 2 * ((i + 1) % L))
    if not S.ok: tot['inconsistent'] = tot.get('inconsistent', 0) + 1; continue
    (u0, f), (u1, h) = holes; assert (u0, u1) == (0, 2)
    comb = f[1] == 1 and (f[2] == 3 or f[3] == 2) and h[3] == 3 and (h[0] == 1 or h[1] == 0)
    c = dict(col=0, hyp=0, cn=0, hyp_cn=0, h1=0, h1_hyp_cn=0)
    for t in range(T):
        E = S.colour(rng)
        adj = [[int(frozenset((x, y)) in E) for y in range(n)] for x in range(n)]
        c['col'] += 1
        hyp = comb and any(aut(n, block(adj, v), f) for v in (0, 1)) and any(aut(n, block(adj, v), h) for v in (0, 1))
        cn = any(adj[v][0] != adj[v][1] and adj[v][2] != adj[v][3] for v in range(4, n))
        H = h1(n, tau, adj)
        c['hyp'] += hyp; c['cn'] += cn; c['hyp_cn'] += hyp and cn; c['h1'] += H; c['h1_hyp_cn'] += H and hyp and cn
    kind = ('comb' if comb else 'nocomb') + ('/hyp-always' if c['hyp'] == T else '/hyp-some' if c['hyp'] else '/hyp-never') \
        + ('/cn-always' if c['cn'] == T else '/cn-some' if c['cn'] else '/cn-never') + ('/H1-some' if c['h1'] else '/H1-never')
    tot[kind] = tot.get(kind, 0) + 1
    if '-v' in sys.argv: print(n, I, F, kind, c)
    assert c['h1_hyp_cn'] == 0, 'contradiction with the Lean theorem'
print(sys.argv[1], 'L =', L, 'distinct systems:', len(seen))
for k in sorted(tot): print(f'  {tot[k]:4d}  {k}')
