#!/usr/bin/env python3
"""Round 65, line AVG: seeded search for ONE witness graph in a STRUCTURED family (script only; not a result).
n = 2m + f, tau = (0 1)(2 3)...; pair i = {2i, 2i+1}.
 MG = Hamiltonian cycle i ~ i+1 on the pairs, all blocks straight (2i ~ 2(i+1), 2i+1 ~ 2(i+1)+1), except
      `ncross` crossed blocks at random positions;
 other pair blocks: complete iff (j - i) mod m in a random symmetric connection set (a circulant pattern);
 inner edges: all or none (random); fixed vertices: joined to both vertices of the pairs of a random set,
 random among themselves.
The pair part has dihedral partial symmetries; the fixed vertices break them (H1 is filtered).
Filters and enumeration as in search.py.  Usage: search_circ.py m f seed_lo seed_hi [ncross [inflate]]"""
import sys, random, itertools, time
import numpy as np, networkx as nx
from avg_lib import Prof, cost, enum_data, parse
m, f, lo, hi = (int(v) for v in sys.argv[1:5]); ncross = int(sys.argv[5]) if len(sys.argv) > 5 else 0
INFL = int(sys.argv[6]) if len(sys.argv) > 6 else 0   # use the admissible non-minimal spanning cost s0 + INFL
n = 2 * m + f
tau = [x ^ 1 if x < 2 * m else x for x in range(n)]
def gen(seed):
    rnd = random.Random(seed)
    A = np.zeros((n, n), dtype=int)
    def setb(x, y, v): A[x, y] = A[y, x] = v
    crossed = set(rnd.sample(range(m), ncross))
    for i in range(m):
        j = (i + 1) % m
        for e in (0, 1): setb(2 * i + e, 2 * j + (e ^ (i in crossed)), 1)
    conn = {d for d in range(2, m // 2 + 1) if rnd.random() < 0.5}
    for i, j in itertools.combinations(range(m), 2):
        d = min((j - i) % m, (i - j) % m)
        if d in conn:
            for x in (2 * i, 2 * i + 1):
                for y in (2 * j, 2 * j + 1): setb(x, y, 1)
    if rnd.random() < 0.5:
        for i in range(m): setb(2 * i, 2 * i + 1, 1)
    for g in range(2 * m, n):
        for i in range(m):
            if rnd.random() < 0.5: setb(g, 2 * i, 1); setb(g, 2 * i + 1, 1)
        for h in range(g + 1, n):
            if rnd.random() < 0.5: setb(g, h, 1)
    return A
stats = {}; seen = set()
for seed in range(lo, hi):
    A = gen(seed)
    P = Prof(n, A.tolist(), tau)
    if not P.H1 or P.metric() != (True, True, 2, 2): continue
    assert len(P.medges) == m
    s0, ranks, _ = cost(P, 7)
    if s0 is None: stats['s0>7'] = stats.get('s0>7', 0) + 1; continue
    t, tr, _ = cost(P, 7, trees_only=True)
    if t is None or s0 + t > n: stats[('s0+t>n', s0, t)] = stats.get(('s0+t>n', s0, t), 0) + 1; continue
    s0 += INFL            # SpanBound is monotone: s0 + INFL is admissible when s0 + INFL + t <= n
    if s0 + t > n: continue
    k0, k1 = n - 2 * s0, n - 3 * s0
    if m > k0: stats[('empty range', s0)] = stats.get(('empty range', s0), 0) + 1; continue
    if m * s0 + 1 <= n: continue
    assert m > n - 4 * s0, "two-pin range nonempty: not covered"
    t0 = time.time()
    rep = enum_data(P, P.reps, k0, k1 if m <= k1 else 0); r = parse(rep)
    key = (s0, k0 - m, r['count'] + r['count1'] > 0)
    stats[key] = stats.get(key, 0) + 1
    if r['count'] + r['count1'] == 0:
        g6 = nx.to_graph6_bytes(nx.from_numpy_array(A), header=False).decode().strip()
        print(f"seed {seed} s0(used)={s0} t={t} k<= {k0} (room {k0-m}) data={r['data']} rigid={r['rigid']} count={r['count']} pin1data={r['data1']} "
              f"pin1count={r['count1']} NO DATUM g6={g6} ({time.time()-t0:.1f}s)", flush=True)
print(f"m={m} f={f} ncross={ncross} summary:", sorted(stats.items(), key=str))
