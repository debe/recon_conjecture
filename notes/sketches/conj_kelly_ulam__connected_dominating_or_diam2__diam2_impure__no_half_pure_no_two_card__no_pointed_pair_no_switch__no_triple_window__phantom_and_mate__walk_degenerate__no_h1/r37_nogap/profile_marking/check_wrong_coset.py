"""Control for notebook.md section 4 (round 37, line profile_marking).

For one hand-built graph G = G(A, C, eps) of check_example.py and every B in Omega = Aut(J).C,
print how close G(B, C, eps) is to having the deck of G: common cards, |B cap C|, and the
number of 2-subsets U of W with G[U + x + y] of each isomorphism type (pair-anchored Kelly
counts of r35 Claim 3 with |U| = 2).  No enumeration of graphs.

Usage: python3 check_wrong_coset.py [E9|E10|E10d|E10e]
"""
import sys
from itertools import combinations
from collections import Counter
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
import importlib.util

spec = importlib.util.spec_from_file_location("ce", "check_example.py")
src = open("check_example.py").read().rsplit("\nmain()", 1)[0]
ns = {}
exec(compile(src, "check_example.py", "exec"), ns)
build, iso, minus, auts = ns["build"], ns["iso"], ns["minus"], ns["auts"]

name = sys.argv[1] if len(sys.argv) > 1 else "E9"
G, x, y = build(name)
V = list(G.nodes)
W = [v for v in V if v not in (x, y)]
J = minus(G, x, y)
A = frozenset(set(G[x]) - {y})
C = frozenset(set(G[y]) - {x})
eps = G.has_edge(x, y)
Gam = auts(J)
Om = sorted({frozenset(g[v] for v in C) for g in Gam}, key=sorted)
SC = [g for g in Gam if frozenset(g[v] for v in C) == C]


def make(B):
    K = J.copy()
    K.add_nodes_from([x, y])
    K.add_edges_from((x, t) for t in B)
    K.add_edges_from((y, t) for t in C)
    if eps:
        K.add_edge(x, y)
    return K


def common_cards(K1, K2):
    c2 = [minus(K2, v) for v in K2.nodes]
    used = [False] * len(c2)
    n = 0
    for v in K1.nodes:
        c = minus(K1, v)
        for i, d in enumerate(c2):
            if not used[i] and iso(c, d):
                used[i] = True
                n += 1
                break
    return n


def anchored(K, k):
    reps, cnt = [], Counter()
    for U in combinations(W, k):
        S = K.subgraph(list(U) + [x, y])
        for i, R in enumerate(reps):
            if iso(S, R):
                cnt[i] += 1
                break
        else:
            reps.append(S.copy())
            cnt[len(reps) - 1] += 1
    return reps, cnt


def same_anchored(K1, K2, k):
    r1, c1 = anchored(K1, k)
    r2, c2 = anchored(K2, k)
    if len(r1) != len(r2):
        return False
    for i, R in enumerate(r1):
        js = [j for j, Q in enumerate(r2) if iso(R, Q)]
        if not js or c2[js[0]] != c1[i]:
            return False
    return True


print("example", name, " A =", sorted(A), " C =", sorted(C))
for B in Om:
    H = make(B)
    tag = "A" if B == A else ("C (twins)" if B == C else "")
    print(" B =", sorted(B), tag, " |B cap C| =", len(B & C), " iso to G:", iso(H, G),
          " common cards:", common_cards(G, H), "of", len(V),
          " anchored counts equal for |U|=1,2,3:",
          [same_anchored(G, H, k) for k in (1, 2, 3)])
