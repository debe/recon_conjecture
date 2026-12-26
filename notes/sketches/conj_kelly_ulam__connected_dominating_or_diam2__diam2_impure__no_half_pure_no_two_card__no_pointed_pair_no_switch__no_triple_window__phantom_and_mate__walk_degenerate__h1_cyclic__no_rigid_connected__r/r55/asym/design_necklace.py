#!/usr/bin/env python3
"""Design search (R5 kill test) on decorated CFI necklaces WITH fixed vertices.
usage: design3.py <mode odd|any> <L> <nF> <time limit s>
Quotient vertices: 3L pair orbits (A_u, R_u, R'_u) and nF fixed vertices.  Decoration bits: iota on
pair orbits; one bit per unordered non-matching pair of quotient vertices (complete block /
fixed-vertex attachment / edge inside F).  T = {A_u}.  Asked: a decoration with H1 such that
every quotient vertex outside T has a non-trivial deletion symmetry."""
import itertools, random, sys, time
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher, categorical_node_match

mode = sys.argv[1]; L = int(sys.argv[2]); nF = int(sys.argv[3]); LIMIT = float(sys.argv[4])
names = []
for u in range(L): names += [("A", u), ("R", u), ("Rp", u)]
NP = len(names)
names += [("F", k) for k in range(nF)]
idx = {nm: i for i, nm in enumerate(names)}
NV = len(names)
Medges = {}
for u in range(L):
    A, R, Rp, A1 = idx[("A", u)], idx[("R", u)], idx[("Rp", u)], idx[("A", (u + 1) % L)]
    for (p, q, s) in ((A, R, 0), (R, A1, 0), (Rp, A1, 0), (A, Rp, 1)):
        Medges[frozenset((p, q))] = s
M = nx.Graph(); 
for i in range(NV): M.add_node(i, kind=int(i >= NP))
M.add_edges_from(tuple(e) for e in Medges)
Q = {frozenset((idx[("A", 0)], idx[("R", 0)])), frozenset((idx[("A", 0)], idx[("Rp", 0)]))}
offT = [i for i, nm in enumerate(names) if nm[0] != "A"]
nm_ = categorical_node_match("kind", 0)

def is_cut(H, odd):
    col = {}
    for s in H.nodes:
        if s in col: continue
        col[s] = 0; st = [s]
        while st:
            p = st.pop()
            for q in H[p]:
                want = col[p] ^ (frozenset((p, q)) in odd)
                if q not in col: col[q] = want; st.append(q)
                elif col[q] != want: return False
    return True
def parity(H, g):
    keep = {e for e in map(frozenset, H.edges) if (Medges[frozenset(g[v] for v in e)] ^ Medges[e])}
    carry = {e for e in map(frozenset, H.edges) if (Medges[frozenset(g[v] for v in e)] ^ Medges[e] ^ (e in Q))}
    k, c = is_cut(H, keep), is_cut(H, carry)
    return 0 if k else 1 if c else None

Lam = [g for g in GraphMatcher(M, M, node_match=nm_).isomorphisms_iter()]
bits = [("iota", i) for i in range(NP)] + [("blk", frozenset((i, j))) for i in range(NV) for j in range(i + 1, NV)
                                            if frozenset((i, j)) not in Medges]
bid = {b: k for k, b in enumerate(bits)}
def act(g, b): return ("iota", g[b[1]]) if b[0] == "iota" else ("blk", frozenset(g[v] for v in b[1]))
def involves(b, x): return b[1] == x if b[0] == "iota" else x in b[1]
delsym = {}
for x in offT:
    H = M.subgraph([v for v in M if v != x])
    gs = [g for g in GraphMatcher(H, H, node_match=nm_).isomorphisms_iter() if any(g[v] != v for v in g)]
    delsym[x] = [(g, parity(H, g)) for g in gs]
print("|Lam| =", len(Lam), "bits =", len(bits), "deletion symmetries:", {names[x]: len(delsym[x]) for x in offT})

def cover_rank(dec):
    n = 2 * NP + nF
    vs = lambda p: (2 * p, 2 * p + 1) if p < NP else (2 * NP + (p - NP),)
    adj = [[0] * n for _ in range(n)]
    def add(a, b): adj[a][b] = adj[b][a] = 1
    for e, s in Medges.items():
        p, q = tuple(e)
        for ee in (0, 1): add(2 * p + ee, 2 * q + (ee ^ s))
    for b, val in zip(bits, dec):
        if not val: continue
        if b[0] == "iota": add(2 * b[1], 2 * b[1] + 1)
        else:
            p, q = tuple(b[1])
            for a in vs(p):
                for c in vs(q): add(a, c)
    P = 2_147_483_647
    vecs = []; w = [1] * n
    for _ in range(n):
        vecs.append([v % P for v in w]); w = [sum(adj[x][y] * w[y] for y in range(n)) % P for x in range(n)]
    deg = [sum(r) for r in adj]
    for d in set(deg): vecs.append([1 if deg[x] == d else 0 for x in range(n)])
    rows = [r[:] for r in vecs]; rk = 0
    for c in range(n):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] % P), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], P - 2, P); rows[rk] = [(v * inv) % P for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % P:
                f = rows[i][c]; rows[i] = [(a - f * b) % P for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk

rnd = random.Random(7)
nontriv = [g for g in Lam if any(g[v] != v for v in g)]
gact = [[bid[act(g, b)] for b in bits] for g in nontriv]
dact = {x: [([bid[act(g, b)] if not involves(b, x) else -1 for b in bits], p, g) for g, p in delsym[x]
            if p is not None and (mode != "odd" or p == 1)] for x in offT}
stats = {"leaves": 0, "h1fail": 0, "pruned": [0] * (len(offT) + 1)}
t0 = time.time()
def find(par, a):
    while par[a] != a: par[a] = par[par[a]]; a = par[a]
    return a
def forced(par):
    cl = [find(par, k) for k in range(len(bits))]
    return any(all(cl[ga[k]] == cl[k] for k in range(len(bits))) for ga in gact), cl
def dfs(depth, par, chosen):
    if time.time() - t0 > LIMIT: raise TimeoutError
    f, cl = forced(par)
    if f: stats["pruned"][depth] += 1; return
    if depth == len(offT):
        stats["leaves"] += 1
        reps = sorted(set(cl))
        for _ in range(30):
            val = {r: rnd.randint(0, 1) for r in reps}
            dec = [val[c] for c in cl]
            if any(all(dec[ga[k]] == dec[k] for k in range(len(bits))) for ga in gact): continue
            if cover_rank(dec) == NP + nF:
                print("FOUND mode", mode, "L", L, "nF", nF, "parities", [p for _, p, _ in chosen])
                print("dec =", [(b[0], sorted(b[1]) if b[0] == "blk" else b[1]) for b, v in zip(bits, dec) if v])
                print("g =", [dict(g) for _, _, g in chosen])
                sys.exit(0)
        stats["h1fail"] += 1
        return
    x = offT[depth]
    for (ga, p, g) in dact[x]:
        par2 = par[:]
        for k in range(len(bits)):
            if ga[k] >= 0:
                a, c = find(par2, k), find(par2, ga[k])
                if a != c: par2[a] = c
        dfs(depth + 1, par2, chosen + [(ga, p, g)])
try:
    dfs(0, list(range(len(bits))), [])
    print("exhausted:", mode, "L", L, "nF", nF, "leaves", stats["leaves"], "leaves without H1 sample", stats["h1fail"], "pruned by depth", stats["pruned"])
except TimeoutError:
    print("TIME LIMIT:", mode, "L", L, "nF", nF, "leaves", stats["leaves"], "h1fail", stats["h1fail"], "pruned by depth", stats["pruned"])
