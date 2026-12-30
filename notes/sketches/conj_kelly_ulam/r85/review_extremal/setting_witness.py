"""Deck-free witness for RingSettingFEmpty, p=q=2: literal check of every clause except the cards.
Usage: setting_witness.py e f extra extraM seed
Encoding: orbit x of the base = lower vertex x, tau x = x+N (so x < tau x and rep = lower vertex)."""
import sys, random, itertools
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
e, f, extra, xm, seed = map(int, sys.argv[1:6])
rng = random.Random(seed)
P = 2**61 - 1

def rank(rows):
    rows = [[x % P for x in r] for r in rows]
    rk = 0
    for c in range(len(rows[0])):
        p = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[rk], rows[p] = rows[p], rows[rk]
        inv = pow(rows[rk][c], -1, P)
        for i in range(rk + 1, len(rows)):
            if rows[i][c]:
                t = rows[i][c] * inv % P
                rows[i] = [(a - t * b) % P for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk

a, A1, A2, b = 0, 1, 2, 3
cur = 4
Ep = [b]
for _ in range(e):
    Ep.append(cur); cur += 1
c = Ep[-1]
C1, C2 = cur, cur + 1
cur += 2
Fp = [a]
if f:
    Fp = []
    for _ in range(f):
        Fp.append(cur); cur += 1
    Fp.append(a)
d = Fp[0]
N = cur + extra
n = 2 * N
tau = lambda x: (x + N) % n
ring = [(a, A1), (A1, b), (a, A2), (A2, b), (c, C1), (C1, d), (c, C2), (C2, d)] + list(zip(Ep, Ep[1:])) + list(zip(Fp, Fp[1:]))
Q = {frozenset((b, A1)), frozenset((b, A2))}

def closed(vs):
    return frozenset(frozenset((vs[i], vs[(i + 1) % len(vs)])) for i in range(len(vs)))

W = [closed([a, A] + Ep + [C] + (Fp[:-1] if f else [])) for A in (A1, A2) for C in (C1, C2)]
L = e + f + 4
assert all(len(w) == L for w in W) and len(set(W)) == 4
neg = {frozenset((A2, b)), frozenset((C2, d))}

def adj(sgn, comp, inner, Q=frozenset()):
    A = [[0] * n for _ in range(n)]
    for k, s in sgn.items():
        x, y = k
        s = -s if k in Q else s
        for sh in (0, 1):
            u = x + sh * N
            v = y + (sh if s == 1 else 1 - sh) * N
            A[u][v] = A[v][u] = 1
    for x, y in comp:
        for u in (x, x + N):
            for v in (y, y + N):
                A[u][v] = A[v][u] = 1
    for x in inner:
        A[x][x + N] = A[x + N][x] = 1
    return A

found = tried = 0
best = None
stat = {}
while tried < 400 and found < 40:
    tried += 1
    sgn = {}
    for i, x in enumerate(ring):
        k = frozenset(x)
        sgn[k] = -1 if k in neg else 1 if i < 8 else rng.choice([1, -1])
    rest = [frozenset(z) for z in itertools.combinations(range(N), 2) if frozenset(z) not in sgn]
    for z in rng.sample(rest, min(xm, len(rest))):
        sgn[z] = rng.choice([1, -1])
    comp = [tuple(z) for z in rest if z not in sgn and rng.random() < .5]
    inner = [x for x in range(N) if rng.random() < .5]
    G = adj(sgn, comp, inner)
    K = adj(sgn, comp, inner, Q)
    assert all(G[tau(x)][tau(y)] == G[x][y] for x in range(n) for y in range(n))
    # M from its definition
    M = nx.Graph()
    M.add_nodes_from(range(n))
    for i in range(n):
        for j in range(n):
            if i != j and i < tau(i) and j < tau(j) and G[i][j] != G[i][tau(j)]:
                M.add_edge(i, j)
    assert set(map(frozenset, M.edges)) == set(sgn)
    rep = lambda x: min(x, tau(x))
    assert all(K[x][y] == (G[x][y] ^ (frozenset((rep(x), rep(y))) in Q)) for x in range(n) for y in range(n) if x != y)
    ok = True
    for z in nx.simple_cycles(M, length_bound=L):
        z = closed(z)
        if len(z & Q) % 2 and (len(z) < L or z not in W):
            ok = False
            break
    if not ok:
        continue
    assert all(len(w & Q) % 2 == 1 for w in W)
    # H1: the span of walk vectors and degree classes is the space of all tau-invariant functions
    w = [[1] * n]
    for _ in range(n):
        w.append([sum(w[-1][y] for y in range(n) if G[x][y]) for x in range(n)])
    rows = w + [[int(w[1][x] == dd) for x in range(n)] for dd in set(w[1])]
    if rank(rows) != N:
        continue
    # not a cut, brute force over subsets of the lower sheet
    assert not any({z for z in sgn if sum(m >> x & 1 for x in z) == 1} == Q for m in range(2**N))
    found += 1
    ka = next(k for k in range(n + 1) if w[k][A1] != w[k][A2])
    kc = next(k for k in range(n + 1) if w[k][C1] != w[k][C2])
    stat[ka + kc] = stat.get(ka + kc, 0) + 1
    if best is None:
        best = (G, K, ka, kc)
print(f"e,f={e},{f} N={N} n={n} L={L} extraM={xm}: tried {tried}, all non-deck clauses hold {found}; "
      f"kappa_A+kappa_C histogram {dict(sorted(stat.items()))}; compiled conclusion asks >= {n + 1 - L}")
if best:
    G, K, ka, kc = best
    def gr(A):
        H = nx.Graph()
        H.add_nodes_from(range(n))
        H.add_edges_from((i, j) for i in range(n) for j in range(i) if A[i][j])
        return H
    H, J = gr(G), gr(K)
    cnt = 0
    for v in range(n):
        g, h = H.copy(), J.copy()
        g.remove_node(v); h.remove_node(v)
        if nx.weisfeiler_lehman_graph_hash(g, iterations=4) == nx.weisfeiler_lehman_graph_hash(h, iterations=4):
            cnt += GraphMatcher(g, h).is_isomorphic()
    print(" first witness graph6", nx.to_graph6_bytes(H, header=False).decode().strip(),
          " tau x = x+N; a,A1,A2,b,c,C1,C2,d =", (a, A1, A2, b, c, C1, C2, d), " kappas", ka, kc,
          " aligned isomorphic cards", cnt, "of", n)
