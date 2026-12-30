"""Test of Theorem A (chain_tear_iso) on class-system designs: f commutes with tau off the pairs of u and of
c = f^{-1}(tau u), and f(tau c) = tau f(tau u).  Claim: F = swap(tau u, f(tau u)) o f is an isomorphism K -> G.
Designs: strands 'S' (f equivariant off the chain) with equivariant extra cycles.  Not a search."""
import random, collections
from gensys import classes
from strands import design
rng = random.Random(7); stat = collections.Counter()
for L in range(3, 8):
    for extras in ([], [(L, 0)], [(L-1, 0)], [(2, 0)], [(3, 0)], [(2, 0), (3, 0)]):
        for z in (0, 1, 2):
            n, tau, f, u = design(L, 'S', extras, z)
            a = tau[u]; b = f[a]; c = f.index(a)
            assert all(f[tau[x]] == tau[f[x]] for x in range(n) if x not in (u, a, c, tau[c])) and f[tau[c]] == tau[b]
            fnd, S = classes(n, tau, f, u)
            roots = sorted({fnd(S(x, y)) for x in range(n) for y in range(x+1, n)})
            F = list(f); F[a] = a; F[c] = b
            for T in range(4000):
                p = rng.choice([0.3, 0.5, 0.7]); col = {r: int(rng.random() < p) for r in roots}
                G = [[0]*n for _ in range(n)]
                for x in range(n):
                    for y in range(x+1, n): G[x][y] = G[y][x] = col[fnd(S(x, y))]
                K = [[0]*n for _ in range(n)]
                for x in range(n):
                    for y in range(n):
                        if x != y and x != u and y != u: K[x][y] = G[f[x]][f[y]]
                for y in range(n):
                    if y not in (a, u): K[u][y] = K[y][u] = K[a][tau[y]]
                K[u][a] = K[a][u] = G[a][u]
                ok = all((K[x][y] == G[x][y] and K[x][tau[y]] == G[x][tau[y]]) or (K[x][y] == G[x][tau[y]] and K[x][tau[y]] == G[x][y])
                         for x in range(n) for y in range(n) if x != y)
                if not ok: stat['not a twist'] += 1; continue
                iso = all(K[x][y] == G[F[x]][F[y]] for x in range(n) for y in range(n))
                same = all(K[x][y] == G[x][y] for x in range(n) for y in range(n))
                stat[('twist', 'K=G' if same else 'K!=G', 'F iso' if iso else 'F NOT iso')] += 1
print(sorted(stat.items(), key=str))
