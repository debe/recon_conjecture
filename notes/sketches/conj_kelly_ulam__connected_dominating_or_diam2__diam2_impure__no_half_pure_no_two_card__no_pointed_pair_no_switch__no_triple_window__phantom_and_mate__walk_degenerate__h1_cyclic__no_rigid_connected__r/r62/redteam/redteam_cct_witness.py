#!/usr/bin/env python3
"""Red-team witness search against R62C.CheapCutTarget (script only; nothing here is a result).

Idea.  CheapCutTarget quantifies over ALL admissible (s0, t).  Take t = a tree-spanning cost and
s0 = n - t (SpanBound is monotone and s' <= t <= n - t).  Then (b) asks ties only for patterns on
<= t vertices, and (c) is vacuous (only length 1, impossible).  By the compiled `rh_tie_of_even`,
(b) holds whenever every Q-odd closed walk of MG is longer than t.  So a G with H1, TreeSpan t,
2t <= n, and a diagonal-tied non-cut Q of Q-odd girth > t refutes CheapCutTarget.

Construction.  MG = circulant C_L(1, a) on L pairs, a^2 = -1 mod L, L odd.  Signs: '1'-edges
straight (+1), 'a'-edges crossed (-1).  Q = ALL edges of MG, so B^Q = -B; multiplication by a maps
B to -B, so the odd powers of B have zero diagonal: the WD (diagonal) tie holds.  MG is not
bipartite (L odd), so Q is not a cut; Q-odd closed walks = odd closed walks of MG.
Decoration: blocks between non-adjacent pairs homogeneous (random empty/complete), no inner edges,
F fixed vertices joined to random pairs (both vertices) and randomly among themselves.
Usage: cct_witness.py L a F seed tmax"""
import sys, random, itertools
from collections import deque
import numpy as np
import networkx as nx

L, a, F, seed, tmax = (int(v) for v in sys.argv[1:6])
assert (a * a + 1) % L == 0 and L % 2 == 1
rnd = random.Random(seed)
n = 2 * L + F
tau = [x ^ 1 if x < 2 * L else x for x in range(n)]
G = nx.Graph(); G.add_nodes_from(range(n))
mg = set()
for i in range(L):
    for d, cross in ((1, False), (a, True)):
        j = (i + d) % L
        mg.add(frozenset((i, j)))
        if cross:
            G.add_edge(2 * i, 2 * j + 1); G.add_edge(2 * i + 1, 2 * j)
        else:
            G.add_edge(2 * i, 2 * j); G.add_edge(2 * i + 1, 2 * j + 1)
for i, j in itertools.combinations(range(L), 2):
    if frozenset((i, j)) in mg: continue
    if rnd.random() < 0.5:
        for x in (2 * i, 2 * i + 1):
            for y in (2 * j, 2 * j + 1):
                G.add_edge(x, y)
for f in range(2 * L, n):
    for i in range(L):
        if rnd.random() < 0.5:
            G.add_edge(f, 2 * i); G.add_edge(f, 2 * i + 1)
    for g in range(f + 1, n):
        if rnd.random() < 0.5: G.add_edge(f, g)
A = [set(G[x]) for x in range(n)]
assert all((tau[y] in A[tau[x]]) == (y in A[x]) for x in range(n) for y in range(n))
reps = [2 * i for i in range(L)]
# MG as the Lean definition computes it, and B
MGl = {(r, s) for r in reps for s in reps if r < s and ((s in A[r]) != ((s + 1) in A[r]))}
assert MGl == {(2 * min(e), 2 * max(e)) for e in map(tuple, mg)}, "MG mismatch"
B = np.zeros((L, L), dtype=object)
for i in range(L):
    for j in range(L):
        B[i, j] = int(2 * j in A[2 * i]) - int(2 * j + 1 in A[2 * i])
BQ = np.array([[(-B[i, j] if (2 * min(i, j), 2 * max(i, j)) in MGl else B[i, j]) for j in range(L)] for i in range(L)], dtype=object)
P0 = np.identity(L, dtype=object); P1 = np.identity(L, dtype=object); ok = True
for k in range(1, 2 * L + 3):
    P0 = P0.dot(B); P1 = P1.dot(BQ)
    if any(P0[i, i] != P1[i, i] for i in range(L)): ok = False; print("diag tie fails at k", k); break
print(f"L={L} a={a} F={F} seed={seed}: n={n}, p={L}, orbits={n-L}, edges={G.number_of_edges()}")
print("WD diagonal tie (k <= 2L+2):", ok)
# Q-odd girth = shortest odd closed walk in MG (BFS on bipartite double cover)
adjM = {i: [] for i in range(L)}
for e in mg:
    i, j = tuple(e); adjM[i].append(j); adjM[j].append(i)
og = None
for s in range(L):
    dist = {(s, 0): 0}; dq = deque([(s, 0)])
    while dq:
        v, par = dq.popleft()
        for w in adjM[v]:
            st = (w, par ^ 1)
            if st not in dist: dist[st] = dist[(v, par)] + 1; dq.append(st)
    d = dist.get((s, 1))
    og = d if og is None else min(og, d)
print("MG bipartite:", nx.is_bipartite(nx.Graph([tuple(e) for e in mg])), "=> Q = E(MG) is a cut iff bipartite; Q-odd girth =", og)
deg = [len(A[x]) for x in range(n)]
orb = sorted({min(x, tau[x]) for x in range(n)})
PR = 2147483647
def rank_rows(vecs):
    basis = {}
    for v in vecs:
        v = np.array(v, dtype=np.int64) % PR
        for c in range(len(orb)):
            if v[c] == 0: continue
            if c in basis: v = (v - v[c] * basis[c]) % PR
            else:
                v = (v * pow(int(v[c]), PR - 2, PR)) % PR; basis[c] = v; break
    return len(basis)
Am = nx.to_numpy_array(G, nodelist=range(n), dtype=np.int64)
w = [np.ones(n, dtype=np.int64)]
for _ in range(len(orb) + 2): w.append((Am @ w[-1]) % PR)
inds = [np.array([1 if deg[x] == dd else 0 for x in range(n)], dtype=np.int64) for dd in sorted(set(deg))]
print("H1 rank form (walk+deg, mod p):", rank_rows([v[orb] for v in w + inds]), "need", len(orb),
      "; Krylov rank:", rank_rows([v[orb] for v in w]), "; #degrees D =", len(set(deg)))
# rooted trees
trees = {1: [()]}
def parts(rem, maxs, maxi):
    if rem == 0: yield (); return
    for s in range(min(rem, maxs), 0, -1):
        top = maxi if s == maxs else len(trees[s]) - 1
        for i in range(top, -1, -1):
            for r in parts(rem - s, s, i): yield ((s, i),) + r
for k in range(2, tmax + 1): trees[k] = sorted(set(parts(k - 1, k - 1, len(trees[k - 1]) - 1)))
vec = {}; out = []; basis = {}
def ins(v):
    v = v.copy()
    for c in range(len(orb)):
        if v[c] == 0: continue
        if c in basis: v = (v - v[c] * basis[c]) % PR
        else:
            v = (v * pow(int(v[c]), PR - 2, PR)) % PR; basis[c] = v; return
tT = None
for k in range(1, tmax + 1):
    for i, t in enumerate(trees[k]):
        h = np.ones(n, dtype=np.int64)
        for (s, j) in t: h = (h * ((Am @ vec[(s, j)]) % PR)) % PR
        vec[(k, i)] = h; ins(h[orb])
    out.append((k, len(basis)))
    if len(basis) == len(orb): tT = k; break
print("tree rank by size:", out, "=> TreeSpan t_T =", tT)
c1 = nx.is_connected(G); Gc = nx.complement(G)
print("diam G, diam Gc:", nx.diameter(G) if c1 else None, nx.diameter(Gc) if nx.is_connected(Gc) else None)
if tT is not None and og is not None:
    print(f"VERDICT: H1 {rank_rows([v[orb] for v in w + inds]) == len(orb)}, WD-tie {ok}, Q non-cut, Q-odd girth {og} > t_T {tT}: {og > tT}; 2 t_T <= n: {2 * tT <= n}")
nx.write_graph6(G, f"cct_L{L}_a{a}_F{F}_s{seed}.g6", header=False)
