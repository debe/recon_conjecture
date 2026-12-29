#!/usr/bin/env python3
"""Round 82, line RUNG2, second evaluator (written separately from amb.py; evidence only).
For G = H - S and K = H' - S': exact walk profiles (Python integers, closed and total walks of
lengths 0..2n), isomorphism tests by networkx VF2 (no canonical forms, no repo tools, no numpy).
Prints: G ~ K?, profile multisets equal?, and the set of t in G for which some s in K has
profile(K, s) = profile(G, t) and K - s isomorphic to G - t.
usage: verify_pair.py <specG> <S as a,b,..> <specK> <S' as a,b,..>"""
import sys, os
import networkx as nx
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from graphs import named

def sub(spec, S):
    H = named(spec); H.remove_nodes_from(S)
    return nx.convert_node_labels_to_integers(H, ordering='sorted')

def profiles(G):
    n = G.number_of_nodes()
    nb = [list(G[v]) for v in range(n)]
    prof = [[] for _ in range(n)]
    for v in range(n):
        x = [0] * n; x[v] = 1                      # x = A^k e_v
        for _ in range(2 * n + 1):
            prof[v].append((x[v], sum(x)))
            x = [sum(x[u] for u in nb[w]) for w in range(n)]
    return [tuple(p) for p in prof]

ints = lambda s: [] if s == '-' else [int(x) for x in s.split(',')]
gs, S, ks, S2 = sys.argv[1], ints(sys.argv[2]), sys.argv[3], ints(sys.argv[4])
G, K = sub(gs, S), sub(ks, S2)
n = G.number_of_nodes()
pg, pk = profiles(G), profiles(K)
iso = nx.is_isomorphic(G, K)
tied = sorted(pg) == sorted(pk)
def card(X, v):
    Y = X.copy(); Y.remove_node(v); return Y
kc = {}
for s in range(n):
    kc.setdefault(pk[s], []).append(card(K, s))
covered = []
for t in range(n):
    Ct = card(G, t)
    if any(nx.faster_could_be_isomorphic(Ct, Cs) and nx.is_isomorphic(Ct, Cs) for Cs in kc.get(pg[t], [])):
        covered.append(t)
print(f"G={gs}-{S} K={ks}-{S2} n={n}: isomorphic={iso} profile multisets equal (exact, lengths 0..{2*n})={tied} "
      f"coverage={len(covered)} of {n}" + ("  RUNG 2 (if not isomorphic and tied)" if len(covered) == n else ""))
print("  covered t:", covered)
