#!/usr/bin/env python3
"""Round 57 signedspec: shared helpers.  A 'profile' is a signed graph (M, sigma) on NP tau-pairs plus a
tau-symmetric decoration (complete blocks, fixed points).  Vertices 2p, 2p+1 are the pair p; fixed points last.
No enumeration over graphs: the callers build ONE explicit graph per profile from a seeded decoration."""
import itertools, random
from collections import Counter
from fractions import Fraction
import networkx as nx

def build(NP, medges, seed, nfix, pblock, pfix, pff=0.5, inner=()):
    """medges: dict {(p,q): sign} with p<q.  Returns n, adj."""
    rnd = random.Random(seed)
    n = 2 * NP + nfix
    adj = [[0] * n for _ in range(n)]
    def add(a, b): adj[a][b] = adj[b][a] = 1
    for (p, q), sign in medges.items():
        if sign > 0: add(2 * p, 2 * q); add(2 * p + 1, 2 * q + 1)
        else:        add(2 * p, 2 * q + 1); add(2 * p + 1, 2 * q)
    for p in inner: add(2 * p, 2 * p + 1)
    for p in range(NP):
        for q in range(p + 1, NP):
            if (p, q) not in medges and rnd.random() < pblock:
                for a in (2 * p, 2 * p + 1):
                    for b in (2 * q, 2 * q + 1): add(a, b)
    for f in range(2 * NP, n):
        for p in range(NP):
            if rnd.random() < pfix:
                add(2 * p, f); add(2 * p + 1, f)
        for g in range(2 * NP, f):
            if rnd.random() < pff: add(f, g)
    return n, adj

def tau_of(NP): return lambda x: x ^ 1 if x < 2 * NP else x

def twist(adj, NP, Qpairs):
    """Lean `tw`: flip the block between pairs p,q for {p,q} in Q."""
    n = len(adj); T = tau_of(NP)
    Q = {frozenset(e) for e in Qpairs}
    def D(x, y):
        if x >= 2 * NP or y >= 2 * NP: return False
        return x // 2 != y // 2 and frozenset((x // 2, y // 2)) in Q
    return [[(1 - adj[x][y]) if D(x, y) else adj[x][y] for y in range(n)] for x in range(n)]

def matmul(A, B):
    n = len(A); m = len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(m)] for i in range(n)]

def rank_q(rows):
    M = [[Fraction(x) for x in r] for r in rows]
    r = 0
    for c in range(len(M[0])):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def to_nx(adj):
    n = len(adj); g = nx.Graph(); g.add_nodes_from(range(n))
    g.add_edges_from((x, y) for x in range(n) for y in range(x) if adj[x][y]); return g

def diam(adj):
    g = to_nx(adj)
    return nx.diameter(g) if nx.is_connected(g) else None

def comp(adj):
    n = len(adj)
    return [[int(x != y and not adj[x][y]) for y in range(n)] for x in range(n)]

def h1_rank(adj):
    n = len(adj); rows = []; w = [1] * n
    for _ in range(n):
        rows.append(list(w)); w = [sum(adj[x][y] * w[y] for y in range(n)) for x in range(n)]
    degs = [sum(r) for r in adj]
    for d in set(degs): rows.append([int(degs[x] == d) for x in range(n)])
    return rank_q(rows)

def is_aut_tau(adj, NP):
    T = tau_of(NP); n = len(adj)
    return all(adj[T(x)][T(y)] == adj[x][y] for x in range(n) for y in range(n))

def Bmat(adj, NP):
    """Lean B on representatives 2p (2p < tau(2p) = 2p+1): B[p][q] = A(2p,2q) - A(2p,2q+1)."""
    return [[adj[2 * p][2 * q] - adj[2 * p][2 * q + 1] for q in range(NP)] for p in range(NP)]

def matching_graph(adj, NP):
    return {(p, q) for p in range(NP) for q in range(p + 1, NP)
            if adj[2 * p][2 * q] != adj[2 * p][2 * q + 1]}

def diag_tie(B, BQ, kmax):
    n = len(B); P = [[int(i == j) for j in range(n)] for i in range(n)]; PQ = [r[:] for r in P]
    for _ in range(kmax + 1):
        if any(P[i][i] != PQ[i][i] for i in range(n)): return False
        P = matmul(P, B); PQ = matmul(PQ, BQ)
    return True

def is_cut(NP, medges_set, Q):
    """Q subset of E(M): is Q = delta(S) for some S?  2-colour check on M with Q-parity."""
    Q = {frozenset(e) for e in Q}; col = {}
    nb = {p: [] for p in range(NP)}
    for (p, q) in medges_set: nb[p].append(q); nb[q].append(p)
    for s in range(NP):
        if s in col: continue
        col[s] = 0; st = [s]
        while st:
            x = st.pop()
            for y in nb[x]:
                c = col[x] ^ (frozenset((x, y)) in Q)
                if y not in col: col[y] = c; st.append(y)
                elif col[y] != c: return False
    return True

def card(adj, v):
    keep = [i for i in range(len(adj)) if i != v]
    return [[adj[i][j] for j in keep] for i in keep]

def walk_labels(M, kmax):
    n = len(M); P = [[int(i == j) for j in range(n)] for i in range(n)]
    lab = [[] for _ in range(n)]
    for _ in range(kmax + 1):
        for u in range(n): lab[u].append((sum(P[u]), P[u][u]))
        P = matmul(P, M)
    return Counter(tuple(l) for l in lab)

def wl1_hist(M):
    """canonical colour refinement run to n rounds; returns the list of per-round histograms."""
    n = len(M); col = [0] * n; out = []
    nb = [[w for w in range(n) if M[u][w]] for u in range(n)]
    for _ in range(n):
        col = [hash((col[u], tuple(sorted(col[w] for w in nb[u])))) for u in range(n)]
        out.append(Counter(col))
    return out

def wl2_hist(M):
    n = len(M)
    col = {(a, b): hash((a == b, M[a][b])) for a in range(n) for b in range(n)}
    for _ in range(n * n):
        new = {(a, b): hash((col[(a, b)], tuple(sorted((col[(a, c)], col[(c, b)]) for c in range(n)))))
               for a in range(n) for b in range(n)}
        stable = len(set(new.values())) == len(set(col.values()))
        col = new
        if stable: break
    return Counter(col.values())

def compare_cards(adj, K, do_wl2=True, do_iso=True):
    n = len(adj); kmax = 2 * n
    res = dict(walk=[], wl1=[], wl2=[], iso=[], wl1round={})
    for v in range(n):
        CG, CK = card(adj, v), card(K, v)
        if walk_labels(CG, kmax) == walk_labels(CK, kmax): res["walk"].append(v)
        hg, hk = wl1_hist(CG), wl1_hist(CK)
        eq = [a == b for a, b in zip(hg, hk)]
        if all(eq): res["wl1"].append(v)
        else: res["wl1round"][v] = eq.index(False) + 1
        if do_wl2 and wl2_hist(CG) == wl2_hist(CK): res["wl2"].append(v)
        if do_iso and nx.is_isomorphic(to_nx(CG), to_nx(CK)): res["iso"].append(v)
    return res
