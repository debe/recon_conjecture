#!/usr/bin/env python3
"""Independent red-team re-check of W9 (round 62 SEP): different enumeration, different canonical form,
different rank code.  Only unbalanced subsets are compared (balanced ones are matched by local switching,
the bijection of rh_diff/twEquiv; argued in the review), plus a full comparison for sizes <= FULLK as a
cross-check of that reduction.
Usage: w9_indep.py <g6file> [KMAX] [FULLK]"""
import sys, itertools
from collections import Counter, defaultdict
sys.path.insert(0, "/home/db/repositories/recon_conjecture/tools/search")
import networkx as nx
from small_graphs import _leaves

g6 = open(sys.argv[1]).read().strip().encode()
KMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 8
FULLK = int(sys.argv[3]) if len(sys.argv) > 3 else 0
G = nx.from_graph6_bytes(g6)
n = G.number_of_nodes()
tau = [x ^ 1 if x < 16 else x for x in range(n)]
A = [set(G[x]) for x in range(n)]
assert all((tau[y] in A[tau[x]]) == (y in A[x]) for x in range(n) for y in range(n)), "tau not aut"
deg = [len(A[x]) for x in range(n)]
print("n", n, "edges", G.number_of_edges(), "degrees", sorted(set(deg)))

# ---- H1 rank form (two primes, own elimination) on the orbit quotient
orbits = sorted({min(x, tau[x]) for x in range(n)})
oi = {o: i for i, o in enumerate(orbits)}
def rank_mod(rows, p):
    rows = [[v % p for v in r] for r in rows]
    rk, ncol = 0, len(rows[0])
    for c in range(ncol):
        piv = None
        for i in range(rk, len(rows)):
            if rows[i][c]:
                piv = i; break
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], p - 2, p)
        rows[rk] = [(v * inv) % p for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                f = rows[i][c]; rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk
w = [[1] * n]
for _ in range(len(orbits) + 2):
    w.append([sum(w[-1][y] for y in A[x]) for x in range(n)])
proj = lambda vec: [vec[o] for o in orbits]   # tau-invariant vectors: restrict to representatives
for v in w: assert all(v[x] == v[tau[x]] for x in range(n))
inds = [[1 if deg[x] == d else 0 for x in range(n)] for d in sorted(set(deg))]
for p in (1000000007, 998244353):
    print("prime", p, "rank walk+deg", rank_mod([proj(v) for v in w + inds], p),
          "rank walk", rank_mod([proj(v) for v in w], p), "orbits", len(orbits))

# ---- MG, Q, cut test, TW
reps = [x for x in range(16) if x < tau[x]]
MG = {(a, b) for a in reps for b in reps if a < b and ((b in A[a]) != (tau[b] in A[a]))}
print("MG edges", len(MG))
# homogeneous blocks between distinct pairs and inner edges
inner = [a for a in reps if tau[a] in A[a]]
print("inner pair edges", inner)
Q = {(2, 10), (2, 12), (4, 10), (4, 12)}
assert Q <= MG
def cut(Q):
    lab = {reps[0]: 0}; st = [reps[0]]
    nb = defaultdict(list)
    for a, b in MG: nb[a].append(b); nb[b].append(a)
    while st:
        a = st.pop()
        for b in nb[a]:
            t = lab[a] ^ ((min(a, b), max(a, b)) in Q)
            if b not in lab: lab[b] = t; st.append(b)
            elif lab[b] != t: return False
    return len(lab) == len(reps)
print("Q is cut:", cut(Q))
rep = [min(x, tau[x]) for x in range(n)]
K = [set(s) for s in A]
for x in range(n):
    for y in range(n):
        if rep[x] != rep[y] and (min(rep[x], rep[y]), max(rep[x], rep[y])) in Q:
            if y in A[x]: K[x].discard(y)
            else: K[x].add(y)
assert all((y in K[x]) == (x in K[y]) for x in range(n) for y in range(n))
assert all((tau[y] in K[tau[x]]) == (y in K[x]) for x in range(n) for y in range(n))

def unbalanced(S):
    U = {rep[v] for v in S if v < 16}
    E = [(a, b) for (a, b) in MG if a in U and b in U]
    lab = {}
    nb = defaultdict(list)
    for a, b in E: nb[a].append(b); nb[b].append(a)
    for s0 in U:
        if s0 in lab: continue
        lab[s0] = 0; st = [s0]
        while st:
            a = st.pop()
            for b in nb[a]:
                t = lab[a] ^ ((min(a, b), max(a, b)) in Q)
                if b not in lab: lab[b] = t; st.append(b)
                elif lab[b] != t: return True
    return False

def rooted_canon(adj, S, x):
    S = list(S); idx = {v: i for i, v in enumerate(S)}
    la = [frozenset(idx[u] for u in adj[v] if u in idx) for v in S]
    edges = [(i, j) for i in range(len(S)) for j in la[i] if i < j]
    r = idx[x]
    cells = [[r], [i for i in range(len(S)) if i != r]] if len(S) > 1 else [[r]]
    best = None
    for order in _leaves(la, cells):
        pos = {v: i for i, v in enumerate(order)}
        b = tuple(sorted((min(pos[a], pos[c]), max(pos[a], pos[c])) for a, c in edges))
        if best is None or b < best: best = b
    return (len(S), best)

def connected_sets(adj, seeds, kmax, allowed, need_core):
    """All connected vertex sets of size <= kmax containing >= one seed, inside `allowed`; prune by
    the number of core vertices still reachable.  Dedupe by frozenset."""
    seen = set()
    frontier = [frozenset([s]) for s in seeds]
    seen.update(frontier)
    out = []
    while frontier:
        nxt = []
        for S in frontier:
            out.append(S)
            if len(S) == kmax: continue
            nb = set()
            for v in S: nb |= adj[v]
            nb -= S
            for v in nb:
                if v not in allowed: continue
                T = S | {v}
                core = sum(1 for u in T if u < 16)
                if core + (kmax - len(T)) < need_core: continue
                if T not in seen:
                    seen.add(T); nxt.append(T)
        frontier = nxt
    return out

dist = nx.multi_source_dijkstra_path_length(G, list(range(16)))
allowed = {v for v in range(n) if dist[v] <= KMAX - 4}
def ub_decks(adj):
    decks = defaultdict(Counter)
    sets = connected_sets(adj, list(range(16)), KMAX, allowed, 4)
    cnt = 0
    for S in sets:
        if sum(1 for u in S if u < 16) < 4 or not unbalanced(S): continue
        cnt += 1
        for x in S:
            decks[x][rooted_canon(adj, S, x)] += 1
    return decks, cnt, len(sets)
dG, cG, tG = ub_decks(A)
dK, cK, tK = ub_decks(K)
print(f"unbalanced connected sets <= {KMAX}: G {cG} (of {tG} enumerated), TW {cK} (of {tK})")
diff = [x for x in set(dG) | set(dK) if dG[x] != dK[x]]
sizes = sorted({t[0] for x in diff for t in set(dG[x]) | set(dK[x]) if dG[x][t] != dK[x][t]})
print("roots with different unbalanced rooted decks:", sorted(diff), "sizes", sizes)

if FULLK:
    def full_decks(adj, roots):
        decks = {}
        for x in roots:
            sets = connected_sets(adj, [x], FULLK, set(range(n)), 0)
            decks[x] = Counter(rooted_canon(adj, S, x) for S in sets)
        return decks
    roots = list(range(min(32, n)))   # core, g's and u's (the only roots near Q)
    fG = full_decks(A, roots); fK = full_decks(K, roots)
    print(f"FULL check sizes <= {FULLK} at roots 0..31: differing roots", [x for x in roots if fG[x] != fK[x]])
