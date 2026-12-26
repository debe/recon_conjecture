import sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from review_necklace_cov import build  # noqa (runs nothing heavy? guarded below)
P = (1 << 61) - 1
def rank_mod(vecs):
    rows = [list(v) for v in vecs]; r = 0; m = len(rows[0])
    for c in range(m):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] % P), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], P - 2, P)
        rows[r] = [x * inv % P for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % P:
                f = rows[i][c]; rows[i] = [(a - f * b) % P for a, b in zip(rows[i], rows[r])]
        r += 1
    return r
for L in (3, 4, 5, 6):
    for seed in (0, 1, 2):
        n, NP, adj, mset, pairs = build(L, seed)
        vecs = []; v = [1] * n
        for k in range(n + 1):
            vecs.append(v[:]); v = [sum(adj[i][j] * v[j] for j in range(n)) % P for i in range(n)]
        deg = [sum(r) for r in adj]
        for d in set(deg): vecs.append([1 if deg[i] == d else 0 for i in range(n)])
        orbits = NP + (n - 2 * NP)
        print(f"L={L} seed={seed} n={n} rank={rank_mod(vecs)} orbits={orbits} H1={rank_mod(vecs)==orbits}")
