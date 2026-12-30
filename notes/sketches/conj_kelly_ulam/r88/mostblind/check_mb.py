#!/usr/bin/env python3
"""Round 88 MOSTBLIND: second, separately written check of a witness file (n / tau / Q / names / edges).
Shares no code with mb.py, bl.py or mlib.py; no prescribed maps.  Isomorphism tests use an own
individualise-and-refine search (no networkx); H1 uses exact rationals.
Checks: tau involutive automorphism of G; K = G with the matching blocks in Q swapped, tau-invariant;
degree window; connectivity and diameters; H1 exact; matching graph M; Q is not a cut; walk ties (equal
diagonals of all powers of the signed pair matrix B and of B^Q); blind holes; K not iso G;
blind share on Q-odd cycles of M.
usage: check_mb.py <witness> [maxcyclelen=8]"""
import sys, itertools
from fractions import Fraction
lines = dict(l.split(' ', 1) for l in open(sys.argv[1]).read().strip().split('\n'))
n = int(lines['n']); tau = list(map(int, lines['tau'].split()))
names = lines['names'].split() if 'names' in lines else [str(v) for v in range(n)]
E = {frozenset(map(int, e.split('-'))) for e in lines['edges'].split()}
Q = {frozenset(map(int, e.split('-'))) for e in lines['Q'].split()}
maxlen = int(sys.argv[2]) if len(sys.argv) > 2 else 8
A = [[int(frozenset((x, y)) in E) for y in range(n)] for x in range(n)]
assert all(tau[tau[v]] == v for v in range(n)), 'tau not an involution'
assert all(A[tau[x]][tau[y]] == A[x][y] for x in range(n) for y in range(n)), 'tau not an automorphism of G'
rep = [min(v, tau[v]) for v in range(n)]
pairs = [v for v in range(n) if v < tau[v]]
fixed = [v for v in range(n) if tau[v] == v]
for e in Q:
    i, j = tuple(e)
    assert i in pairs and j in pairs and A[i][j] != A[i][tau[j]], 'Q block is not a matching block'
K = [[A[x][tau[y]] if frozenset((rep[x], rep[y])) in Q else A[x][y] for y in range(n)] for x in range(n)]
assert all(K[x][y] == K[y][x] for x in range(n) for y in range(n)) and all(K[x][x] == 0 for x in range(n))
assert all(K[tau[x]][tau[y]] == K[x][y] for x in range(n) for y in range(n)), 'tau not an automorphism of K'
deg = [sum(r) for r in A]
print(f'n = {n}  edges = {sum(deg) // 2}  pairs = {len(pairs)}  fixed = {len(fixed)}  deg min/max = {min(deg)}/{max(deg)}'
      f'  window [2, n-3]: {min(deg) >= 2 and max(deg) <= n - 3}')
def diam(M):
    best = 0
    for s in range(n):
        dist = {s: 0}; fr = [s]
        while fr:
            nx_ = []
            for u in fr:
                for v in range(n):
                    if M[u][v] and v not in dist: dist[v] = dist[u] + 1; nx_.append(v)
            fr = nx_
        if len(dist) < n: return None
        best = max(best, max(dist.values()))
    return best
Ac = [[int(x != y and not A[x][y]) for y in range(n)] for x in range(n)]
print('diam G =', diam(A), ' diam complement =', diam(Ac), ' (None = disconnected)')
# exact H1
orbs = pairs + fixed
rows = []; w = [Fraction(1)] * n
for _ in range(n + 1):
    rows.append([w[o] for o in orbs]); w = [sum(w[q] for q in range(n) if A[p][q]) for p in range(n)]
for d in set(deg): rows.append([Fraction(int(deg[o] == d)) for o in orbs])
def rank(M):
    M = [r[:] for r in M]; rk = 0
    for c in range(len(M[0])):
        p = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        for i in range(rk + 1, len(M)):
            if M[i][c] != 0:
                f = M[i][c] / M[rk][c]; M[i] = [x - f * y for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk
rk = rank(rows)
print(f'tau-orbits: {len(orbs)}  rank of walk + degree-class span: {rk}  H1: {rk == len(orbs)}')
# matching graph, cut test
ME = {frozenset((i, j)) for i, j in itertools.combinations(pairs, 2) if A[i][j] != A[i][tau[j]]}
nbM = {i: [j for j in pairs if frozenset((i, j)) in ME] for i in pairs}
lab = {}; cut = True
for r0 in pairs:
    if r0 in lab: continue
    lab[r0] = 0; st = [r0]
    while st:
        u = st.pop()
        for v in nbM[u]:
            t = lab[u] ^ (frozenset((u, v)) in Q)
            if v not in lab: lab[v] = t; st.append(v)
            elif lab[v] != t: cut = False
print(f'M: {len(pairs)} pairs, {len(ME)} edges: {sorted(tuple(sorted((names[a], names[b]))) for a, b in map(tuple, ME))}')
print('Q =', sorted(tuple(sorted((names[a], names[b]))) for a, b in map(tuple, Q)), ' Q is a cut:', cut)
# walk ties: signed pair matrix B (diagonal -iota), B^Q
idx = {p: k for k, p in enumerate(pairs)}; m = len(pairs)
B = [[0] * m for _ in range(m)]
for i in pairs:
    B[idx[i]][idx[i]] = -A[i][tau[i]]
    for j in pairs:
        if i != j: B[idx[i]][idx[j]] = A[i][j] - A[i][tau[j]]
BQ = [[-B[idx[i]][idx[j]] if frozenset((i, j)) in Q else B[idx[i]][idx[j]] for j in pairs] for i in pairs]
def mul(X, Y): return [[sum(X[i][k] * Y[k][j] for k in range(m)) for j in range(m)] for i in range(m)]
P1, P2 = B, BQ; bad = None
for k in range(1, m + 2):
    d1 = [P1[i][i] for i in range(m)]; d2 = [P2[i][i] for i in range(m)]
    if d1 != d2 and bad is None: bad = (k, [names[pairs[i]] for i in range(m) if d1[i] != d2[i]])
    P1, P2 = mul(P1, B), mul(P2, BQ)
print('walk ties (diag B^k = diag (B^Q)^k, k <= pairs + 1):', 'hold' if bad is None else f'FAIL first at k = {bad[0]} at pairs {bad[1]}')
# own isomorphism test: individualise and refine on the disjoint union
def refine(adjs, col):
    N = len(col)
    while True:
        sig = [(col[v], tuple(sorted(col[u] for u in adjs[v]))) for v in range(N)]
        ids = {s: i for i, s in enumerate(sorted(set(sig)))}
        new = [ids[s] for s in sig]
        if len(set(new)) == len(set(col)): return new
        col = new
def iso(M1, M2):
    N = len(M1)
    adjs = [[u for u in range(N) if M1[v][u]] for v in range(N)] + [[N + u for u in range(N) if M2[v][u]] for v in range(N)]
    def rec(col):
        col = refine(adjs, col)
        c1 = sorted(col[:N]); c2 = sorted(col[N:])
        if c1 != c2: return None
        cnt = {}
        for c in col[:N]: cnt[c] = cnt.get(c, 0) + 1
        multi = [c for c in cnt if cnt[c] > 1]
        if not multi:
            inv = {col[N + v]: v for v in range(N)}
            f = [inv[col[v]] for v in range(N)]
            return f if all(M1[x][y] == M2[f[x]][f[y]] for x in range(N) for y in range(N)) else None
        c = min(multi, key=lambda c: (cnt[c], c)); v = col.index(c); top = max(col) + 1
        for u in range(N):
            if col[N + u] == c:
                col2 = col[:]; col2[v] = top; col2[N + u] = top
                r = rec(col2)
                if r is not None: return r
        return None
    return rec([0] * (2 * N))
def card(M, x): return [[M[a][b] for b in range(n) if b != x] for a in range(n) if a != x]
blind = [x for x in range(n) if iso(card(K, x), card(A, x)) is not None]
print(f'blind holes ({len(blind)} of {n}, beta = {len(blind) / n:.4f}):', [names[x] for x in blind])
print('   fixed blind:', [names[x] for x in blind if tau[x] == x], ' pair-vertex blind:', [names[x] for x in blind if tau[x] != x])
print('K iso G:', iso(K, A) is not None)
# Q-odd cycles of M and blind share
blindpair = {p for p in pairs if p in blind and tau[p] in blind}
best = None; count = 0
def dfs(path, parity):
    global best, count
    u = path[-1]
    for v in nbM[u]:
        par = parity ^ (frozenset((u, v)) in Q)
        if v == path[0] and len(path) >= 3 and path[1] < path[-1]:
            if par:
                count += 1
                sh = Fraction(sum(1 for p in path if p in blindpair), len(path))
                if best is None or sh > best[0] or (sh == best[0] and len(path) < len(best[1])): best = (sh, path[:])
        elif v > path[0] and v not in path and len(path) < maxlen:
            dfs(path + [v], par)
for s in pairs: dfs([s], 0)
print(f'Q-odd cycles of M up to length {maxlen}: {count};  M-pairs with both vertices blind: {[names[p] for p in sorted(blindpair) if nbM[p]]}')
if best: print(f'   best blind share on a Q-odd cycle: {best[0]} on {[names[p] for p in best[1]]}')
