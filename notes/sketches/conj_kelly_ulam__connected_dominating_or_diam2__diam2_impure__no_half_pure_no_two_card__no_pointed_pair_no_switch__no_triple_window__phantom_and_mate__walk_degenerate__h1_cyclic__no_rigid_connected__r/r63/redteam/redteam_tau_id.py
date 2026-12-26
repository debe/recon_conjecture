#!/usr/bin/env python3
"""Degenerate members of BigSepClass with tau = id (no pairs): then hcov and hrig are vacuous
(k = 1, J = []) and the class asks only H1 G id, SpanBound G id s0, TreeSpan G id t, s0 + t <= n,
1 + 2*s0 <= n.  We take s0 = t (spanBound_of_treeSpan), so it suffices: H1 G id (walk vectors and
degree-class indicators span Q^n) and TreeSpan G id t (rooted-tree hom vectors on <= t vertices
span Q^n) with 2t + 1 <= n.  Ranks mod a large prime (a lower bound for the rational rank, so
rank n certifies full rank).  Random graphs G(n, 1/2)."""
import random, sys
P = 1_000_000_007
def rank(vecs, n):
    rows = [[x % P for x in v] for v in vecs]; r = 0
    for c in range(n):
        piv = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], P - 2, P)
        rows[r] = [x * inv % P for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]; rows[i] = [(a - f * b) % P for a, b in zip(rows[i], rows[r])]
        r += 1
        if r == n: break
    return r
def trees(adj, n, t):
    """rooted-tree hom vectors by size, closure under pend (A h) and wedge (pointwise product)."""
    by = {1: {tuple([1] * n)}}
    for s in range(2, t + 1):
        new = set()
        for h in by[s - 1]:
            new.add(tuple(sum(h[y] for y in adj[x]) for x in range(n)))
        for a in range(2, s):
            b = s - a + 1
            if b < 2 or b > a: continue
            for h1 in by[a]:
                for h2 in by[b]:
                    new.add(tuple(x * y for x, y in zip(h1, h2)))
        by[s] = new
    return [v for s in by for v in by[s]]
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
found = 0
for n in range(9, 14):
    for trial in range(40):
        adj = [set() for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5: adj[i].add(j); adj[j].add(i)
        deg = [len(a) for a in adj]
        w = [[1] * n]
        for _ in range(n): w.append([sum(w[-1][y] for y in adj[x]) for x in range(n)])
        ind = [[1 if deg[x] == d else 0 for x in range(n)] for d in set(deg)]
        if rank(w + ind, n) < n: continue
        tmax = (n - 1) // 2
        if rank(trees(adj, n, tmax), n) == n:
            found += 1
            if found <= 5:
                edges = [(i, j) for i in range(n) for j in adj[i] if i < j]
                print(f"n={n}: H1 G id and TreeSpan G id {tmax} (2t+1<=n): member with vacuous rigidity; edges={edges}")
print("members found:", found)
