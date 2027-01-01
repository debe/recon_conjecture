# r93 cr: exact size of the kernel of the powers-only all-t system on W20 (vacuity/encoding test, rank mod a prime).
# (i) ordered triples of pairs; (ii) symmetric measures on 3-subsets of pairs.
import itertools, numpy as np
from halfgraph_rank import solve_mod, Inc, P
C20 = [[0,0,0,0,0,0,0,1,1,2],[0,0,0,0,1,0,1,0,1,2],[0,0,0,0,1,0,2,1,2,0],[0,0,0,1,0,2,1,2,0,1],[0,1,1,0,0,2,0,1,2,1],
       [0,0,0,2,2,0,2,2,1,0],[0,1,2,1,0,2,0,1,1,2],[1,0,1,2,1,2,1,0,1,2],[1,1,2,0,2,1,1,1,1,2],[2,2,0,1,1,0,2,2,2,1]]
p = 10; n = 20
es = [(a, b, c) for a in range(1, n) for b in range(a, n) for c in range(b, n) if a + b + c <= n - 1]
subs = list(itertools.combinations(range(p), 3))
inc = Inc(len(subs)); res = []
for k in range(6):
    t0 = 3 * n + 7 + 11 * k
    g = solve_mod([[(t0 if i == j else 0) - C20[i][j] for j in range(p)] for i in range(p)], [1] * p)
    pw = [[pow(v, e, P) for v in g] for e in range(n)]
    rows = []
    for (a, b, c) in es:
        r = []
        for (i, j, l) in subs:
            r.append(sum(pw[x][i] * pw[y][j] % P * pw[z][l] % P for (x, y, z) in set(itertools.permutations((a, b, c)))) % P)
        rows.append(r)
    res.append(inc.addblock(rows))
print('W20, symmetric measures on 3-subsets: dim', len(subs), 'ranks after 1..6 parameters', res, 'kernel', len(subs) - res[-1])
