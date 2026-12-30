#!/usr/bin/env python3
"""Round 84 MARKING: find ONE padding frame (W', P', N), |N| = k.  Not a search over graphs of the
conjecture: it looks for a small padding graph.  Conditions (marking.md, Lemma FRAME):
  (F1) P = P' + c0 (c0 joined to N) and its complement have diameter <= 2;
  (F2) the vertices of N have pairwise distinct P'-degrees, all >= k - LO;
  (F3) the vertices of W' \\ N have pairwise distinct P'-degrees, all <= k + HI.
With LO = 2, HI = 1 the frame is usable for every G with 2 <= min degree and max degree <= n - 3.
Usage: frame_search.py LO HI   (random search, fixed seed)
"""
import itertools, sys, random

LO, HI = int(sys.argv[1]), int(sys.argv[2])
random.seed(84)

def diam2(m, nb):
    for a in range(m):
        for b in range(a + 1, m):
            if not (nb[a] >> b & 1) and not (nb[a] & nb[b]):
                return False
    return True

def ok(m, edges, k):
    nb = [0] * (m + 1)
    for a, b in edges:
        nb[a] |= 1 << b; nb[b] |= 1 << a
    deg = [bin(nb[v]).count('1') for v in range(m)]
    dN = deg[:k]; dM = deg[k:]
    if len(set(dN)) < k or len(set(dM)) < m - k or min(dN) < k - LO or max(dM) > k + HI:
        return False
    for c in range(k):
        nb[c] |= 1 << m; nb[m] |= 1 << c
    full = (1 << (m + 1)) - 1
    nbc = [full & ~nb[v] & ~(1 << v) for v in range(m + 1)]
    return diam2(m + 1, nb) and diam2(m + 1, nbc)

for m in range(4, 11):
    pairs = list(itertools.combinations(range(m), 2))
    for k in range(2, m - 1):
        for _ in range(60000):
            p = random.choice([0.3, 0.4, 0.5, 0.6])
            edges = [e for e in pairs if random.random() < p]
            if ok(m, edges, k):
                print('frame: m =', m, 'k =', k, 'edges =', edges, flush=True)
                sys.exit(0)
    print('no frame found with m =', m, flush=True)
