#!/usr/bin/env python3
"""r76 TAME: full clause profile (r73 cand.run: r44 evaluate, r52 review_witness, r57 WD/WF) of
CE(N, C) = Cay(Z_N, C) + edge {0, 1}, tau(t) = 1 - t.  Explicit graph only.  Evidence, not a result.
Usage (repository root): PYTHONPATH=tools/search python3 profile_circ.py <RD> N c1,c2,..."""
import os, sys
RD = sys.argv[1]
sys.path.insert(0, os.path.join(RD, 'r73', 'leaf'))
N = int(sys.argv[2]); half = [int(x) for x in sys.argv[3].split(',')]
sys.argv = sys.argv[:1]
import cand
C = sorted(set(half) | {(-c) % N for c in half})
E = sorted({(min(a, (a + c) % N), max(a, (a + c) % N)) for a in range(N) for c in C} | {(0, 1)})
tau = [(1 - t) % N for t in range(N)]
cand.run(f'CE({N},{half})', N, E, tau)
