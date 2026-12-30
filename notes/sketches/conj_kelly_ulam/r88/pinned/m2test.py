"""Chain length m = 2 with theta = id off the chain pairs: f = (a b1 .. br c)(tb1 .. tbr)(tc) x equivariant extras.
theta = tau f tau f^-1 maps a -> c -> b1 and fixes every vertex off the pairs of a, b1, c.
Question: is a twist K with this card map always isomorphic to G (as for m = 1, chain_tear_iso)?  Sampled colourings of the
class system; K iso G by networkx; H1 by rot3.h1.   usage: m2test.py <seed> <tries>"""
import sys, random, collections
import networkx as nx
from gensys import classes, nxg
from rot3 import h1
def design(r, extras, z):
    a, u = 0, 1; tau = [1, 0]; f = [0, 1]
    def pair():
        p = len(tau); tau.extend([p+1, p]); f.extend([0, 0]); return p, p+1
    B = [pair() for _ in range(r)]; c, tc = pair()
    cyc = [a] + [p for p, _ in B] + [c]
    for i, x in enumerate(cyc): f[x] = cyc[(i+1) % len(cyc)]
    for i, (_, q) in enumerate(B): f[q] = B[(i+1) % r][1]
    f[tc] = tc
    for ell in extras:
        P = [pair() for _ in range(ell)]
        for i, (p, q) in enumerate(P): f[p] = P[(i+1) % ell][0]; f[q] = P[(i+1) % ell][1]
    for _ in range(z): x = len(tau); tau.append(x); f.append(x)
    return len(tau), tau, f, u
rng = random.Random(int(sys.argv[1])); tries = int(sys.argv[2])
for r in range(1, 6):
    for extras in ([], [1], [2], [3], [r], [1, 2]):
        for z in (0, 1, 2):
            n, tau, f, u = design(r, extras, z); a = tau[u]
            th = {f[x]: tau[f[tau[x]]] for x in range(n) if x not in (u, a)}       # theta on V - {u, b}
            c = f.index(a); b = f[a]
            assert th[a] == c and th[c] == b and all(th[x] == x for x in th if x not in (a, c, tau[c], tau[b]))
            fnd, S = classes(n, tau, f, u)
            roots = sorted({fnd(S(x, y)) for x in range(n) for y in range(x+1, n)})
            st = collections.Counter()
            for T in range(tries):
                p = rng.choice([0.3, 0.5, 0.7]); col = {q: int(rng.random() < p) for q in roots}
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
                if not ok: st['not twist'] += 1; continue
                if K == G: st['K=G'] += 1; continue
                rk, no = h1(n, tau, G)
                iso = nx.is_isomorphic(nxg(n, G), nxg(n, K))
                st[('twist', 'H1' if rk == no else 'no H1', 'K iso G' if iso else 'K NOT iso G')] += 1
            print('r', r, 'extras', extras, 'z', z, 'n', n, 'classes', len(roots), sorted(st.items(), key=str), flush=True)
