#!/usr/bin/env python3
"""List systems without a tau-invariant flow, with their forced walk-profile ties.  usage: unexpl.py <log> <L> [max]"""
import sys, random
from bl import System, parse_sys, walk_profile
from flows import rank_mod, orbits
L = int(sys.argv[2]); mx = int(sys.argv[3]) if len(sys.argv) > 3 else 6
rng = random.Random(8502); seen = set(); shown = 0
lines = sorted({l for l in open(sys.argv[1]) if l.startswith('SYS')}, key=lambda l: int(l.split()[1][2:]))
for line in lines:
    n, I, F, tau, holes = parse_sys(line)
    (u0, f), (u1, h) = holes
    rows = [[int(v in o) for v in range(n)] for o in orbits(n, f) + orbits(n, h)]
    reps = sorted({min(v, tau[v]) for v in range(n)})
    rows2 = [[sum(r[v] for v in {o, tau[o]}) for o in reps] for r in rows]
    if len(reps) - rank_mod(rows2) > 0: continue
    S = System(n, tau, Q=[(0, 2)])
    for u, g in holes: S.hole(u, g)
    for i in range(L): S.matching(2 * i, 2 * ((i + 1) % L))
    forced = None
    for t in range(200):
        E = S.colour(rng); prof = walk_profile(n, E)
        eqv = {(x, y) for x in range(n) for y in range(x + 1, n) if prof[x] == prof[y] and tau[x] != y}
        forced = eqv if forced is None else forced & eqv
    print(f"n={n} I={I} F={F} classes={len(S.classes())} forced ties={sorted(forced)}")
    print("   f:", [o for o in orbits(n, f) if len(o) > 1]); print("   h:", [o for o in orbits(n, h) if len(o) > 1])
    shown += 1
    if shown >= mx: break
