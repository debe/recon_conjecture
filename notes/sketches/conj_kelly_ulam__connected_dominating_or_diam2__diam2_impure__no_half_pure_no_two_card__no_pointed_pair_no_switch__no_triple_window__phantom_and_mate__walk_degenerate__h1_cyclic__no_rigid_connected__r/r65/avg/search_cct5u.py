#!/usr/bin/env python3
"""Round 65, line AVG: seeded search for ONE witness with a diagonal-tied non-cut Q (not WD) (script only).
r62 red-team construction `cct` at L = 5, a = 2 (a^2 = -1 mod 5): MG = circulant C_5(1, 2) = K_5 on 5 pairs,
'1'-edges straight, '2'-edges crossed; Q = E(MG) is diagonal-tied and not a cut (K_5 is not bipartite).
Random: inner edges (all or none), F fixed vertices joined to both or none of each pair, and among themselves.
Filters: D2, integral H1, s0 + t <= n, 3 + 2 s0 <= n (range for triangles nonempty), 3 s0 + 1 > n (not cheap).
Then EXHAUSTIVE enumeration of the data of LocalClass for each of the 10 triangles of MG (the chordless cycles).
Usage: search_cct5.py F seed_lo seed_hi"""
import sys, random, itertools, time
import numpy as np, networkx as nx
from avg_lib import Prof, cost, enum_data, parse, chordless_cycles
F, lo, hi = (int(v) for v in sys.argv[1:4]); L, a = 5, 2
n = 2 * L + F
tau = [x ^ 1 if x < 2 * L else x for x in range(n)]
def gen(seed):
    rnd = random.Random(seed)
    A = np.zeros((n, n), dtype=int)
    def setb(x, y, v): A[x, y] = A[y, x] = v
    for i in range(L):
        for d, cross in ((1, 0), (a, 1)):
            j = (i + d) % L
            for e in (0, 1): setb(2 * i + e, 2 * j + (e ^ cross), 1)
    if rnd.random() < 0.5:
        for i in range(L): setb(2 * i, 2 * i + 1, 1)
    for g in range(2 * L, n):
        for i in range(L):
            if rnd.random() < 0.5: setb(g, 2 * i, 1); setb(g, 2 * i + 1, 1)
        for h in range(g + 1, n):
            if rnd.random() < 0.5: setb(g, h, 1)
    return A
stats = {}
for seed in range(lo, hi):
    A = gen(seed)
    P = Prof(n, A.tolist(), tau)
    if not P.H1 or P.metric() != (True, True, 2, 2): continue
    assert len(P.medges) == 10
    Q = P.medges
    assert not P.is_cut(Q)
    if P.diag_tie(Q) is not None: stats['Q=E(MG) not tied'] = stats.get('Q=E(MG) not tied', 0) + 1; continue
    s0, ranks, _ = cost(P, 7)
    if s0 is None: continue
    t, tr, _ = cost(P, 7, trees_only=True)
    if t is None or s0 + t > n: stats[('s0+t>n', s0, t)] = stats.get(('s0+t>n', s0, t), 0) + 1; continue
    k0, k1 = n - 2 * s0, n - 3 * s0
    if 3 > k0: stats[('empty range', s0)] = stats.get(('empty range', s0), 0) + 1; continue
    if 3 * s0 + 1 <= n: stats[('cheap', s0)] = stats.get(('cheap', s0), 0) + 1; continue
    assert 3 > n - 4 * s0
    tot = dict(data=0, rigid=0, count=0, data1=0, count1=0); good = 0
    for Z in chordless_cycles(P.MG):
        assert len(Z) == 3
        r = parse(enum_data(P, Z, k0, k1 if 3 <= k1 else 0))
        for key in tot: tot[key] += r[key]
        good += (r['count'] + r['count1'] > 0)
    key = (s0, k0, good)
    stats[key] = stats.get(key, 0) + 1
    if good == 0:
        g6 = nx.to_graph6_bytes(nx.from_numpy_array(A), header=False).decode().strip()
        print(f"seed {seed} n={n} s0={s0} t={t} k<= {k0} triangles with a datum: {good}/10 totals {tot} NO DATUM g6={g6}", flush=True)
print(f"F={F} summary ((s0, kmax, #triangles with a datum) -> #graphs):", sorted(stats.items(), key=str))
