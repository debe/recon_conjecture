import sys, random, collections
from a4design import *
k, e, seed, tries = map(int, sys.argv[1:5]); rng = random.Random(seed); c = collections.Counter()
for T in range(tries):
    r = build(k, e, rng)
    if r is None: c['tA=A'] += 1; continue
    n, tau, f, EG, EK, _ = r
    rk, no = h1(n, tau, adj(n, EG)); c[no-rk] += 1
print(k, e, sorted(c.items(), key=str))
