"""Round 88 PINNED: pure cyclic (Kocay chain) design.  V = Z_L + {u}, L odd, a = 0, tau = (x -> -x) on Z_L - 0, (a u).
f = rotation x -> x+1 on Z_L, f(u) = u (so f(a) = 1 != a: unpinned).  K - u := f^{-1}(G - u), K(u,y) := K(a, tau y).
Constraints: G tau-symmetric, K tau-symmetric.  Then test: K local twist of G, H1(G), K not iso G.
usage: cyc.py L seed tries
"""
import sys, random, itertools, collections
from rot3 import adj, h1
import networkx as nx
def run(L, seed, tries, verbose=True):
    n = L+1; u = L; a = 0
    tau = [(-x) % L for x in range(L)] + [a]; tau[a] = u
    f = [(x+1) % L for x in range(L)] + [u]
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
    roots = sorted({fnd(S(x, y)) for x in range(n) for y in range(x+1, n)})
    rng = random.Random(seed); stat = collections.Counter(); res = []
    it = itertools.product([0, 1], repeat=len(roots)) if 2**len(roots) <= tries else None
    for T in range(tries):
        if it is not None:
            try: bits = next(it)
            except StopIteration: break
        else: bits = [rng.randint(0, 1) for _ in roots]
        col = dict(zip(roots, bits))
        G = [[0]*n for _ in range(n)]
        for x in range(n):
            for y in range(x+1, n):
                G[x][y] = G[y][x] = col[fnd(S(x, y))]
        K = [[0]*n for _ in range(n)]
        for x in range(L):
            for y in range(L):
                if x != y: K[x][y] = G[f[x]][f[y]]
        for y in range(L):
            if y != a: K[u][y] = K[y][u] = K[a][tau[y]]
        K[u][a] = K[a][u] = G[a][u]
        # local twist test
        ok = True; tw = 0
        for x in range(n):
            for y in range(n):
                if x == y or y == tau[x]:
                    if K[x][y] != G[x][y]: ok = False
                    continue
                same = K[x][y] == G[x][y] and K[x][tau[y]] == G[x][tau[y]]
                swap = K[x][y] == G[x][tau[y]] and K[x][tau[y]] == G[x][y]
                if not (same or swap): ok = False
                elif not same: tw += 1
            if not ok: break
        if not ok: stat['not twist'] += 1; continue
        if tw == 0: stat['K=G'] += 1; continue
        rk, no = h1(n, tau, G)
        if rk != no: stat[('twist, H1 defect', no-rk)] += 1; continue
        iso = nx.is_isomorphic(nx.Graph([(x, y) for x in range(n) for y in range(x) if G[x][y]] + [(x, x) for x in range(n)]),
                               nx.Graph([(x, y) for x in range(n) for y in range(x) if K[x][y]] + [(x, x) for x in range(n)]))
        stat[('twist, H1, iso', iso)] += 1
        if not iso: res.append((n, [(x, y) for x in range(n) for y in range(x+1, n) if G[x][y]], [(x, y) for x in range(n) for y in range(x+1, n) if K[x][y]], tau, f))
    if verbose: print('L', L, 'classes', len(roots), sorted(stat.items(), key=str), flush=True)
    return res
if __name__ == '__main__':
    L = int(sys.argv[1]); r = run(L, int(sys.argv[2]), int(sys.argv[3]))
    for x in r[:3]: print('EXOTIC?', x)
