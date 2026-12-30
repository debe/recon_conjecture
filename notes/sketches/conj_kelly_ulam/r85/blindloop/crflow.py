#!/usr/bin/env python3
"""Round 85 BLINDLOOP.  Equitable-partition form of the flow criterion (Lean: `split_flow_anti`).
For a graph G with pairs P0 = {0,1}, P1 = {2,3}: pi1 = coarsest equitable partition of G1 with 0 and 1
as singleton cells, pi2 = the same for G2 with 2 and 3 as singleton cells, where G1, G2 are G with the
block P0P1 emptied or filled.  A flow is a function with zero sum on every cell of pi1 and of pi2.
The Lean theorem says: under H1 every flow is tau-anti-invariant, so there is no nonzero tau-invariant flow.
usage: crflow.py <log> <L> [colourings] [-all]   (default: only systems without a tau-invariant orbit flow)"""
import sys, random
from bl import System, parse_sys
from flows import rank_mod, orbits
def cr(n, adj, single):
    col = [0] * n
    for i, v in enumerate(single): col[v] = i + 1
    while True:
        sig = [(col[v], tuple(sorted(col[w] for w in range(n) if adj[v][w]))) for v in range(n)]
        ids = {s: i for i, s in enumerate(sorted(set(sig)))}
        new = [ids[s] for s in sig]
        if len(set(new)) == len(set(col)): return new
        col = new
def block(adj, val):
    B = [r[:] for r in adj]
    for x in (0, 1):
        for y in (2, 3): B[x][y] = B[y][x] = val
    return B
def tinv_flows(n, tau, c1, c2):
    rows = [[int(c[v] == k) for v in range(n)] for c in (c1, c2) for k in set(c)]
    reps = sorted({min(v, tau[v]) for v in range(n)})
    rows2 = [[sum(r[v] for v in {o, tau[o]}) for o in reps] for r in rows]
    return len(reps) - rank_mod(rows2)
def main():
    L = int(sys.argv[2]); T = int(sys.argv[3]) if len(sys.argv) > 3 and sys.argv[3].isdigit() else 30
    rng = random.Random(8503); res = {}
    for line in sorted({l for l in open(sys.argv[1]) if l.startswith('SYS')}):
        n, I, F, tau, holes = parse_sys(line)
        (u0, f), (u1, h) = holes
        rows = [[int(v in o) for v in range(n)] for o in orbits(n, f) + orbits(n, h)]
        reps = sorted({min(v, tau[v]) for v in range(n)})
        orbflow = len(reps) - rank_mod([[sum(r[v] for v in {o, tau[o]}) for o in reps] for r in rows]) > 0
        if orbflow and '-all' not in sys.argv: continue
        S = System(n, tau, Q=[(0, 2)])
        for u, g in holes: S.hole(u, g)
        for i in range(L): S.matching(2 * i, 2 * ((i + 1) % L))
        hit = 0
        for t in range(T):
            E = S.colour(rng)
            adj = [[int(frozenset((x, y)) in E) for y in range(n)] for x in range(n)]
            best = max(tinv_flows(n, tau, cr(n, block(adj, v1), (0, 1)), cr(n, block(adj, v2), (2, 3)))
                       for v1 in (0, 1) for v2 in (0, 1))
            hit += best > 0
        key = ('orbit-flow' if orbflow else 'no-orbit-flow', 'CR-flow always' if hit == T else 'CR-flow sometimes' if hit else 'CR-flow never')
        res[key] = res.get(key, 0) + 1
        if '-v' in sys.argv: print(n, I, F, key, hit, T)
    print(sys.argv[1], 'L =', L)
    for k in sorted(res): print('  ', res[k], k)
if __name__ == '__main__': main()
