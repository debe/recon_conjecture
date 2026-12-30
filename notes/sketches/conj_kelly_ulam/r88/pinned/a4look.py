import sys, random, collections
from a4design import *
k, e, seed = map(int, sys.argv[1:4]); rng = random.Random(seed)
while True:
    r = build(k, e, rng)
    if r is None: continue
    n, tau, f, EG, EK, (a,u,b,bp) = r
    M = adj(n, EG); rk, no = h1(n, tau, M)
    if no-rk == 2: break
# walk profile classes
w=[1]*n; prof=[[] for _ in range(n)]
for _ in range(2*n):
    for x in range(n): prof[x].append(w[x])
    w=[sum(w[y] for y in range(n) if M[x][y]) for x in range(n)]
cl=collections.defaultdict(list)
for x in range(n): cl[tuple(prof[x])].append(x)
print('n',n,'rank',rk,'orbits',no)
print('walk classes', sorted(cl.values()))
print('tau', tau); print('f', f)
print('A4 elems', [(i,p) for i,p in enumerate(A4)])
print('N(a)',[x for x in range(n) if M[a][x]],'N(u)',[x for x in range(n) if M[u][x]],'N(b)',[x for x in range(n) if M[b][x]],'N(bp)',[x for x in range(n) if M[bp][x]])
print('deg', [sum(r) for r in M])
