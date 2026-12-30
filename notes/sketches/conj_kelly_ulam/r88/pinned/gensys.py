"""Round 88 PINNED: generic class-system test.  Input (n, tau, f, u): tau involution of V, f permutation of V fixing u,
f(tau u) != tau u.  Unknown tau-symmetric G; K - u := f^{-1}(G - u), K(u,y) := K(tau u, tau y), K(u, tau u) := G(u, tau u).
Constraints: G tau-symmetric, K tau-symmetric off the pair.  Sample 0/1 on slot classes; test K local twist of G with a
twisted block, H1(G), K not iso G.  (Every blind unpinned hole arises this way from its own (tau, f).)"""
import random, itertools, collections
from rot3 import adj, h1
import networkx as nx
def classes(n, tau, f, u):
    a = tau[u]
    par = list(range(n*n))
    def fnd(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    def uni(p, q):
        p, q = fnd(p), fnd(q)
        if p != q: par[p] = q
    S = lambda x, y: x*n+y if x < y else y*n+x
    for x in range(n):
        for y in range(x+1, n):
            uni(S(x, y), S(tau[x], tau[y]))
            if x not in (a, u) and y not in (a, u):
                uni(S(f[x], f[y]), S(f[tau[x]], f[tau[y]]))
    return fnd, S
def nxg(n, M): return nx.Graph([(x, y) for x in range(n) for y in range(x) if M[x][y]] + [(x, x) for x in range(n)])
def search(n, tau, f, u, tries, rng, want=1):
    a = tau[u]; fnd, S = classes(n, tau, f, u)
    roots = sorted({fnd(S(x, y)) for x in range(n) for y in range(x+1, n)})
    stat = collections.Counter(); res = []
    it = itertools.product([0, 1], repeat=len(roots)) if 2**len(roots) <= tries else None
    for T in range(tries):
        if it is not None:
            try: bits = next(it)
            except StopIteration: break
        else:
            p = rng.choice([0.3, 0.5, 0.7]); bits = [int(rng.random() < p) for _ in roots]
        col = dict(zip(roots, bits))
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
        ok = True; tw = 0
        for x in range(n):
            for y in range(n):
                if x == y: continue
                if y == tau[x] or tau[x] == x or tau[y] == y:
                    if K[x][y] != G[x][y]: ok = False; break
                    continue
                same = K[x][y] == G[x][y] and K[x][tau[y]] == G[x][tau[y]]
                swap = K[x][y] == G[x][tau[y]] and K[x][tau[y]] == G[x][y]
                if not (same or swap): ok = False; break
                if not same: tw += 1
            if not ok: break
        if not ok: stat['not twist'] += 1; continue
        if tw == 0: stat['K=G'] += 1; continue
        rk, no = h1(n, tau, G)
        if rk != no: stat[('twist, H1 defect', min(no-rk, 3))] += 1; continue
        iso = nx.is_isomorphic(nxg(n, G), nxg(n, K))
        stat[('twist, H1, K iso G', iso)] += 1
        if not iso:
            res.append((n, tau, f, u, [(x, y) for x in range(n) for y in range(x+1, n) if G[x][y]]))
            if len(res) >= want: break
    return len(roots), stat, res
