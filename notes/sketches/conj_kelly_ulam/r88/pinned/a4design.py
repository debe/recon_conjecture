"""Round 88 PINNED: rotational design for an unpinned blind hole.
W = k regular orbits of A4 (left multiplication) [+ e points fixed by A4]; X = an A4-invariant graph on W;
tau = left mult by t=(01)(23) on W; g = left mult by (012); h = g^-2 t g; A = union of <h>-orbits with tA != A.
G = X + a(A) + b(gA) + b'(g^2 A) + u(tA); inner: a~u iff ii ; b~b' iff ij ; a~b', u~b iff ij ; a~b, u~b' iff not ij.
K = G with the block {a,u}x{b,b'} swapped.  f = g on W, a->b->b'->a, u fixed, is a card map K-u -> G-u with f(a)=b.
Usage: a4design.py k e seed tries
"""
import sys, random, itertools
from fractions import Fraction
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

def compose(p, q):  # p after q
    return tuple(p[q[i]] for i in range(4))
def parity(p):
    return sum(1 for i in range(4) for j in range(i+1, 4) if p[i] > p[j]) % 2
A4 = [p for p in itertools.permutations(range(4)) if parity(p) == 0]
idx = {p: i for i, p in enumerate(A4)}
g = (1, 2, 0, 3)       # 0->1->2->0
t = (1, 0, 3, 2)       # (01)(23)
def inv(p):
    q = [0]*4
    for i in range(4): q[p[i]] = i
    return tuple(q)
h = compose(inv(compose(g, g)), compose(t, g))

def build(k, e, rng):
    nW = 12*k + e
    def act(p, x):
        if x >= 12*k: return x
        c, i = divmod(x, 12)
        return c*12 + idx[compose(p, A4[i])]
    # edge orbits on W
    seen = {}; orbs = []
    for x in range(nW):
        for y in range(x+1, nW):
            if (x, y) in seen: continue
            o = set()
            for p in A4:
                px, py = act(p, x), act(p, y)
                o.add((min(px, py), max(px, py)))
            for q in o: seen[q] = len(orbs)
            orbs.append(sorted(o))
    edges = set()
    for o in orbs:
        if rng.random() < 0.5: edges.update(o)
    # H-orbits on W
    hs = [tuple(range(4)), h, compose(h, h)]
    seenv = set(); horb = []
    for x in range(nW):
        if x in seenv: continue
        o = sorted({act(p, x) for p in hs}); seenv.update(o); horb.append(o)
    A = set()
    for o in horb:
        if rng.random() < 0.5: A.update(o)
    a, u, b, bp = nW, nW+1, nW+2, nW+3
    n = nW + 4
    gA = {act(g, x) for x in A}; ggA = {act(g, x) for x in gA}; tA = {act(t, x) for x in A}
    assert {act(g, x) for x in ggA} == A and {act(t, x) for x in gA} == ggA
    if tA == A: return None
    ii = rng.randint(0, 1); ij = rng.randint(0, 1)
    E = set(edges)
    for x in A: E.add((x, a))
    for x in tA: E.add((x, u))
    for x in gA: E.add((x, b))
    for x in ggA: E.add((x, bp))
    if ii: E.add((a, u))
    if ij: E.add((b, bp)); EG = E | {(a, bp), (u, b)}; EK = E | {(a, b), (u, bp)}
    else: EG = E | {(a, b), (u, bp)}; EK = E | {(a, bp), (u, b)}
    tau = [act(t, x) for x in range(nW)] + [u, a, bp, b]
    f = [act(g, x) for x in range(nW)] + [b, u, bp, a]
    return n, tau, f, EG, EK, (a, u, b, bp)

def adj(n, E):
    M = [[0]*n for _ in range(n)]
    for x, y in E: M[x][y] = M[y][x] = 1
    return M
def h1(n, tau, M):
    orb = sorted({min(v, tau[v]) for v in range(n)}); w = [1]*n; R = []
    for _ in orb:
        R.append([w[o] for o in orb]); w = [sum(w[y] for y in range(n) if M[x][y]) for x in range(n)]
    d = [sum(r) for r in M]
    R += [[int(d[o] == j) for o in orb] for j in set(d)]
    Mx = [[Fraction(x) for x in r] for r in R]; rk = 0
    for c in range(len(orb)):
        p = next((i for i in range(rk, len(Mx)) if Mx[i][c]), None)
        if p is None: continue
        Mx[rk], Mx[p] = Mx[p], Mx[rk]
        for i in range(rk+1, len(Mx)):
            if Mx[i][c]:
                q = Mx[i][c]/Mx[rk][c]; Mx[i] = [x-q*y for x, y in zip(Mx[i], Mx[rk])]
        rk += 1
    return rk, len(orb)
def G_of(n, E, drop=()):
    H = nx.Graph(); H.add_nodes_from(v for v in range(n) if v not in drop)
    H.add_edges_from((x, y) for x, y in E if x not in drop and y not in drop); return H

if __name__ == '__main__':
    k, e, seed, tries = map(int, sys.argv[1:5]); rng = random.Random(seed); found = 0
    for T in range(tries):
        r = build(k, e, rng)
        if r is None: continue
        n, tau, f, EG, EK, (a, u, b, bp) = r
        MG, MK = adj(n, EG), adj(n, EK)
        assert all(MG[x][y] == MG[tau[x]][tau[y]] for x in range(n) for y in range(n))
        assert all(MK[x][y] == MG[f[x]][f[y]] for x in range(n) for y in range(n) if x != u and y != u)
        rk, no = h1(n, tau, MG)
        if rk != no: continue
        iso = nx.is_isomorphic(G_of(n, EG), G_of(n, EK))
        maps = list(itertools.islice(GraphMatcher(G_of(n, EG, (u,)), G_of(n, EK, (u,))).isomorphisms_iter(), 50))
        # maps: G-u -> K-u ; pinned iff a -> a
        pinned = sum(1 for m in maps if m[a] == a)
        print('n', n, 'H1', rk, no, 'K iso G', iso, 'card maps at u', len(maps), 'pinned', pinned, flush=True)
        if not iso:
            found += 1
            name = f'cand_k{k}_e{e}_s{seed}_{found}.txt'
            with open(name, 'w') as F:
                F.write(f'n {n}\ntau ' + ' '.join(map(str, tau)) + '\nf ' + ' '.join(map(str, f)) + f'\nhole {u} widow {a} b {b} taub {bp}\n')
                F.write('edges ' + ' '.join(f'{x}-{y}' for x, y in sorted((min(e), max(e)) for e in EG)) + '\n')
                F.write('kedges ' + ' '.join(f'{x}-{y}' for x, y in sorted((min(e), max(e)) for e in EK)) + '\n')
            if found >= 3: break
    print('done', T+1, 'found', found)
