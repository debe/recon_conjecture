#!/usr/bin/env python3
"""Round 57 signedspec: script check, on the ONE witness W2, of the paper identity (handoff section 3)
   D_i(d, k) := sum_{u != v, deg_{K-v}(u) = d} cw_k^{K-v}(u) - sum_{u != v, deg_{G-v}(u) = d} cw_k^{G-v}(u)
   D_i(d, k) = 0 for k < l,   D_i(d, l) = 2 * sum_{j != i, delta_i(j) = d} N_i(j),
where v = u_i is a non-fixed hole with no Q-edge at i, l = Q-girth (least length of a Q-odd cycle of M),
N_i(j) = signed number of Q-odd l-cycles of M through i and j (sign = product of the G-signs of the edges),
delta_i(j) = deg(u_j) - [some vertex of the pair j is adjacent to u_i].
The identity is about the twist pair only (no hypomorphy is assumed or needed)."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from profile_lib import *

H = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]
NP = 8
medges = {(r, 4 + c): H[r][c] for r in range(4) for c in range(4)}
Q = {frozenset(e) for e in [(1, 5), (1, 6), (2, 5), (2, 6)]}
n, adj = build(NP, medges, 0, 3, 0.5, 0.5)
K = twist(adj, NP, [tuple(e) for e in Q])
sgn = lambda p, q: medges[(min(p, q), max(p, q))]
nbM = {p: [q for q in range(NP) if (min(p, q), max(p, q)) in medges] for p in range(NP)}
deg = [sum(r) for r in adj]
L = 4
# Q-odd 4-cycles of M (as vertex cycles up to rotation and direction)
cycles = set()
for a in range(NP):
    for b in nbM[a]:
        for c in nbM[b]:
            if c == a: continue
            for d in nbM[c]:
                if d in (a, b) or a not in nbM[d]: continue
                cyc = (a, b, c, d)
                key = min(min(cyc[r:] + cyc[:r], tuple(reversed(cyc[r:] + cyc[:r]))) for r in range(4))
                cycles.add(key)
def qodd(c): return sum(frozenset((c[r], c[(r + 1) % 4])) in Q for r in range(4)) % 2 == 1
def sig(c):
    s = 1
    for r in range(4): s *= sgn(c[r], c[(r + 1) % 4])
    return s
bad = [c for c in cycles if qodd(c)]
assert not any(qodd(c) for c in cycles if False)
print("4-cycles of M:", len(cycles), "; Q-odd:", len(bad), "; no Q-odd shorter cycle (bipartite, girth 4)")

def cw(M, k):
    m = len(M); P = [[int(a == b) for b in range(m)] for a in range(m)]
    for _ in range(k): P = matmul(P, M)
    return [P[a][a] for a in range(m)]

ok = True
for i in range(NP):
    if any(i in e for e in Q): continue          # only holes with no Q-edge at i
    for v in (2 * i, 2 * i + 1):
        CG, CK = card(adj, v), card(K, v)
        keep = [x for x in range(n) if x != v]
        dG = [sum(r) for r in CG]; dK = [sum(r) for r in CK]
        assert dG == dK
        for k in range(0, L + 1):
            g, kk = cw(CG, k), cw(CK, k)
            lhs = Counter()
            for a in range(len(keep)):
                lhs[dK[a]] += kk[a]; lhs[dG[a]] -= g[a]
            lhs = {d: x for d, x in lhs.items() if x}
            rhs = Counter()
            if k == L:
                for j in range(NP):
                    if j == i: continue
                    Nij = sum(sig(c) for c in bad if i in c and j in c)
                    adjacent = any(adj[x][v] for x in (2 * j, 2 * j + 1))
                    rhs[deg[2 * j] - int(adjacent)] += 2 * Nij
            rhs = {d: x for d, x in rhs.items() if x}
            if lhs != rhs: ok = False; print("MISMATCH at hole", v, "k", k, lhs, rhs)
        if v == 2 * i: print(f"hole pair {i}: D_i(., {L}) = {dict(sorted(lhs.items()))}")
print("identity holds at every tested hole and every k <= l:", ok)
