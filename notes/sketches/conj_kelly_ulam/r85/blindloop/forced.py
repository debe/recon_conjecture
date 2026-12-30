#!/usr/bin/env python3
"""Which walk-equivalences between different tau-orbits are forced in the reviewer's feasible systems
(two adjacent blind pairs P0, P1 on the triangle P0 P1 P2, twisted block P0P1)?"""
import sys, random
from bl import System, walk_profile, parse_sys
rng = random.Random(85)
seen = set()
for line in open(sys.argv[1]):
    if not line.startswith('SYS'): continue
    if line in seen: continue
    seen.add(line)
    n, I, F, tau, holes = parse_sys(line)
    S = System(n, tau, Q=[(0, 2)])
    for u, f in holes: S.hole(u, f)
    for i in range(3):
        j = (i + 1) % 3; S.matching(2 * i, 2 * j)
    if not S.ok: print('INCONSISTENT', line[:40]); continue
    ncl = len(S.classes())
    forced = None; best = None
    for t in range(300):
        E = S.colour(rng)
        prof = walk_profile(n, E)
        eqv = {(x, y) for x in range(n) for y in range(x + 1, n) if prof[x] == prof[y] and tau[x] != y}
        forced = eqv if forced is None else forced & eqv
        k = len(eqv)
        if best is None or k < best: best = k
    cyc = lambda f: [c for c in cycles(f) if len(c) > 1]
    def cycles(f):
        out, done = [], set()
        for v in range(n):
            if v in done: continue
            c = [v]; done.add(v); w = f[v]
            while w != v: c.append(w); done.add(w); w = f[w]
            out.append(tuple(c))
        return out
    print(f"n={n} I={I} F={F} classes={ncl} forced walk-ties (non-tau)={sorted(forced)} min ties={best}")
    for u, f in holes: print(f"   hole {u}: {cyc(f)}")
