"""look for a walk-corank-two graph outside WR and DWC1: local search minimising the number of WR vertices"""
import sys, random, time
from cover import *
n, seed = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed); t0 = time.time()
def ok(A): return corank(A, n) == 2
best = None; found = 0; runs = 0
while time.time()-t0 < 50:
    while True:
        # start from graphs with an involution moving few pairs, or random
        A = [set() for _ in range(n)]; k = rng.choice([0, 2]); t = list(range(n))
        for i in range(k): t[2*i], t[2*i+1] = 2*i+1, 2*i
        for u in range(n):
            for v in range(u):
                if rng.random() < .5:
                    for x, y in ((u, v), (t[u], t[v])): A[x].add(y); A[y].add(x)
        if ok(A) or time.time()-t0 > 50: break
    s = len(wr(A, n)[0]); runs += 1; stall = 0
    while stall < 250 and time.time()-t0 < 50:
        B = [set(a) for a in A]
        for _ in range(rng.choice([1, 2, 2, 3])):
            u, v = rng.sample(range(n), 2)
            for x, y in {(u, v), (t[u], t[v])}: B[x] ^= {y}; B[y] ^= {x}
            for x in range(n): B[x].discard(x)
        if any((u in B[v]) != (v in B[u]) for u in range(n) for v in range(n)) or not ok(B): stall += 1; continue
        r = len(wr(B, n)[0])
        if r <= s:
            stall = 0 if r < s else stall+1; A, s = B, r
        else: stall += 1
        if s == 0:
            d = dwc1(A, n); found += 1; print('WR-free corank2', 'DWC1', d, [(u, v) for u in range(n) for v in A[u] if u < v], flush=True); break
    best = s if best is None else min(best, s)
print('n', n, 'seed', seed, 'runs', runs, 'min number of WR vertices', best, 'WR-free', found)
