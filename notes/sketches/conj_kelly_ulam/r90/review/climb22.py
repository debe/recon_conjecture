"""planted bi-switch p,q>=2: minimise the number of WR vertices at walk corank two; check the hub lemma on the way:
   if the walk null space of G - r (r in the hub) is just span(a, b), then WR holds at r."""
import sys, random, time
from cover import *
p, q, r, seed = map(int, sys.argv[1:5]); rng = random.Random(seed); t0 = time.time(); n = 2*(p+q)+r
H = range(2*(p+q), n); hub = bad = 0
def score(A):
    global hub, bad
    s = 0
    for x in range(n):
        w = wr_at(A, n, x)
        if x in H:
            d = len(null(walks(A, n, skip=x)+[[int(i == x) for i in range(n)]], n)[0])
            if d == 2:
                hub += 1; bad += w is not True
        s += w is True
    return s
best = 99; free = runs = 0; ex = []
while time.time()-t0 < 50:
    A, _ = planted(p, q, r, rng)
    if corank(A, n) != 2: continue
    s = score(A); stall = 0; runs += 1
    while stall < 150 and time.time()-t0 < 50 and s:
        B = [set(a) for a in A]
        for _ in range(rng.choice([1, 1, 2, 3])):
            u = rng.choice(H)
            if rng.random() < .6 and r > 1:
                v = rng.choice([h for h in H if h != u]); B[u] ^= {v}; B[v] ^= {u}
            else:
                off, m = rng.choice([(0, p), (2*p, q)])
                for v in range(off, off+2*m): B[u].discard(v); B[v].discard(u)
                k = rng.randint(0, m)
                for v in rng.sample(range(off, off+m), k)+rng.sample(range(off+m, off+2*m), k): B[u].add(v); B[v].add(u)
        if corank(B, n) != 2: stall += 1; continue
        t = score(B)
        stall = 0 if t < s else stall+1
        if t <= s: A, s = B, t
    best = min(best, s)
    if s == 0: free += 1; ex.append((dwc1(A, n), [(u, v) for u in range(n) for v in A[u] if u < v]))
print('planted', p, q, r, 'n', n, 'runs', runs, 'min WR vertices', best, 'WR-free', free, 'DWC1 flags', [e[0] for e in ex], '| hub vertices with card null space = span(a,b):', hub, 'violating the hub lemma:', bad)
for e in ex[:2]: print('  ', e)
