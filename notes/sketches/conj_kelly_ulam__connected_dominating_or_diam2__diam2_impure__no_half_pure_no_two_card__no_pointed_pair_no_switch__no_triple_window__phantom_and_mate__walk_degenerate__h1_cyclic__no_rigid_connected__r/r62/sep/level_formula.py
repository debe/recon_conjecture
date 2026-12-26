#!/usr/bin/env python3
"""Round 62, line SEP: script check of the leading-term formula (handoff section 4) on W7 and W8.

For a non-cut Q of odd girth l = 4 and a pair vertex x with representative a, the sketch says
   #K4 through x in G  -  #K4 through x in G^Q  =  sum over the Q-odd 4-cycles Z of MG through a whose two
   chord blocks are complete, of sigma(Z)          (sigma = product of the signs B_ab along Z),
and more generally: no pattern on <= 4 vertices separates at x iff for every chord type (which of the two
chords of the rooted cycle are complete blocks) the Q-odd 4-cycles through a of that type have signed count 0.
Scripts only.  Usage: python3 level_formula.py W7|W8"""
import os, sys, itertools
import numpy as np, networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pmlib import Prof

GRAPHS = {"W7": (b"S?~uEAiTTIJOe[XkQvzR}KNor{M]W@e]C", 20), "W8": (b"T????AiTTJjUe^XnQvzR}K{~??u^wPw?K?NK", 21)}
name = sys.argv[1] if len(sys.argv) > 1 else "W7"
g6, n = GRAPHS[name]
G = nx.from_graph6_bytes(g6)
tau = [x ^ 1 if x < 16 else x for x in range(n)]
A = nx.to_numpy_array(G, nodelist=range(n), dtype=int)
P = Prof(n, A.tolist(), tau)
reps = P.reps
QS = [[(2, 10), (2, 12), (4, 10), (4, 12)], [(2, 10), (2, 14), (6, 10), (6, 14)], [(4, 12), (4, 14), (6, 12), (6, 14)],
      [(2, 10), (2, 12), (4, 12), (4, 14), (6, 10), (6, 14)], [(2, 10), (2, 14), (4, 10), (4, 12), (6, 12), (6, 14)]]


def k4(Am, x):
    nb = [y for y in range(n) if Am[x][y]]
    return sum(1 for t in itertools.combinations(nb, 3) if Am[t[0]][t[1]] and Am[t[0]][t[2]] and Am[t[1]][t[2]])


ok = True
for Q in QS:
    Qs = {frozenset(e) for e in Q}
    K = P.twist(Q)
    rows = []
    for a in reps:
        # 4-cycles a - b - c - d - a of MG through a (c opposite to a), each once
        typed = {}
        for c in reps:
            if c == a or P.MG.has_edge(a, c):
                continue
            for b, d in itertools.combinations([v for v in reps if P.MG.has_edge(a, v) and P.MG.has_edge(c, v)], 2):
                cyc = [(a, b), (b, c), (c, d), (d, a)]
                if sum(frozenset(e) in Qs for e in cyc) % 2 == 0:
                    continue
                sig = 1
                for u, v in cyc:
                    sig *= int(P.B[u, v])
                t = (int(P.A[a, c]), int(P.A[b, d]))          # chord blocks (complete = 1)
                typed[t] = typed.get(t, 0) + sig
        pred = typed.get((1, 1), 0)
        diff = k4(P.A, a) - k4(K, a)
        ok &= (pred == diff)
        rows.append((a, dict(sorted(typed.items())), diff))
    print(f"Q = {Q}")
    for a, typed, diff in rows:
        print(f"   rep {a:2d}: signed counts of Q-odd 4-cycles by chord type (root chord, other chord) {typed}; K4(G) - K4(TW) at the vertex = {diff}")
print(f"{name}: K4 difference equals the signed count of type (1, 1) at every representative and every Q: {ok}")
