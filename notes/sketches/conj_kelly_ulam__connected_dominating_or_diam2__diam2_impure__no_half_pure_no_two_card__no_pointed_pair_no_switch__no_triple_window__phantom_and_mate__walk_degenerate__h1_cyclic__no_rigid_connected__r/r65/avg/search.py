#!/usr/bin/env python3
"""Round 65, line AVG: seeded search for ONE witness graph (script only; nothing here is a result; not an
enumeration for the conjecture: a hunt against the candidate statement `D2 and H1 and cyclic MG => LocalClass`).
Random tau-invariant graph on n = 2m + f vertices whose matching graph is EXACTLY the Hamiltonian cycle on the
m pairs (so every generating family of closed walks contains a walk whose support is all m pairs):
 MG edges i ~ i+1 (matching blocks, random straight/crossed), all other pair blocks homogeneous (random),
 inner edges random, fixed vertices joined to both or none of each pair and among themselves at random.
Filters: D2, integral H1, s0 + t <= n, m + 2 s0 <= n (range of data nonempty), m*s0 + 1 > n (outside the cheap range).
Then EXHAUSTIVE enumeration of the data of LocalClass for the cycle (datum_enum).
Usage: search.py m f seed_lo seed_hi [--stop]"""
import sys, random, itertools, time
import numpy as np, networkx as nx
from avg_lib import Prof, cost, enum_data, parse
m, f, lo, hi = (int(v) for v in sys.argv[1:5]); stop = "--stop" in sys.argv
n = 2 * m + f
tau = [x ^ 1 if x < 2 * m else x for x in range(n)]
def gen(seed):
    rnd = random.Random(seed)
    A = np.zeros((n, n), dtype=int)
    def setb(x, y, v): A[x, y] = A[y, x] = v
    for i in range(m):
        j = (i + 1) % m
        cross = rnd.random() < 0.5
        for e in (0, 1):
            setb(2 * i + e, 2 * j + (e ^ cross), 1)
    for i, j in itertools.combinations(range(m), 2):
        if (j - i) % m in (1, m - 1): continue
        if rnd.random() < 0.5:
            for x in (2 * i, 2 * i + 1):
                for y in (2 * j, 2 * j + 1): setb(x, y, 1)
    for i in range(m):
        if rnd.random() < 0.5: setb(2 * i, 2 * i + 1, 1)
    for g in range(2 * m, n):
        for i in range(m):
            if rnd.random() < 0.5: setb(g, 2 * i, 1); setb(g, 2 * i + 1, 1)
        for h in range(g + 1, n):
            if rnd.random() < 0.5: setb(g, h, 1)
    return A
stats = {}
for seed in range(lo, hi):
    A = gen(seed)
    P = Prof(n, A.tolist(), tau)
    if not P.H1 or P.metric() != (True, True, 2, 2): continue
    assert len(P.medges) == m
    s0, ranks, _ = cost(P, 6)
    if s0 is None: continue
    t, tr, _ = cost(P, 7, trees_only=True)
    if t is None or s0 + t > n: continue
    k0, k1 = n - 2 * s0, n - 3 * s0
    if m > k0 or m * s0 + 1 <= n: continue
    assert m > n - 4 * s0, "two-pin range nonempty: not covered"
    t0 = time.time()
    rep = enum_data(P, P.reps, k0, k1 if m <= k1 else 0); r = parse(rep)
    key = (s0, k0 - m, r['count'] + r['count1'] > 0)
    stats[key] = stats.get(key, 0) + 1
    g6 = nx.to_graph6_bytes(nx.from_numpy_array(A), header=False).decode().strip()
    print(f"seed {seed} s0={s0} t={t} k<= {k0} (room {k0-m}) data={r['data']} rigid={r['rigid']} count={r['count']} pin1data={r['data1']} pin1count={r['count1']} "
          f"{'NO DATUM' if r['count'] + r['count1'] == 0 else ''} g6={g6} ({time.time()-t0:.1f}s)", flush=True)
    if stop and r['count'] + r['count1'] == 0: break
print("summary (s0, room, datum exists) -> #graphs:", sorted(stats.items()))
