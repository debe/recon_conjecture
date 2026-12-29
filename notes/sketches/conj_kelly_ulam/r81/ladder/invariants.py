#!/usr/bin/env python3
"""For the handoff: a cheap vertex invariant that isolates a vertex of S (so that 'v is fixed by
Aut S' has a decidable certificate).  Invariant: number of 4-cliques through x, then the sorted
multiset of that number over the neighbours of x.  Explicit graphs only.
usage: invariants.py <file.g6> <index>"""
import sys, itertools
import networkx as nx
S = nx.from_graph6_bytes(open(sys.argv[1]).read().split()[int(sys.argv[2])].encode())
N = S.number_of_nodes()
k4 = {}
for x in S:
    nb = list(S[x]); c = 0
    for a, b, d in itertools.combinations(nb, 3):
        if S.has_edge(a, b) and S.has_edge(a, d) and S.has_edge(b, d): c += 1
    k4[x] = c
print("K4 through x:", [k4[x] for x in range(N)])
uniq = [x for x in range(N) if list(k4.values()).count(k4[x]) == 1]
print("vertices isolated by the K4 count:", uniq)
lvl2 = {x: (k4[x], tuple(sorted(k4[y] for y in S[x]))) for x in S}
uniq2 = [x for x in range(N) if list(lvl2.values()).count(lvl2[x]) == 1]
print("vertices isolated by (K4 count, multiset over neighbours):", uniq2)
for x in uniq[:3] + [u for u in uniq2 if u not in uniq][:2]:
    H = S.copy(); H.remove_node(x)
    H = nx.convert_node_labels_to_integers(H, ordering='sorted')
    print(f"G = S - {x}: graph6 {nx.to_graph6_bytes(H, header=False).decode().strip()}")
print("S graph6:", nx.to_graph6_bytes(S, header=False).decode().strip())
