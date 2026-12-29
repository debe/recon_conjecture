#!/usr/bin/env python3
"""Check that the literal M of ladder.lean encodes graph 0 of data/sr251256.g6 (bit 25 i + j),
and that deleting vertex 23 (order kept) gives the graph6 quoted in ladder.md."""
import re, os, sys
import networkx as nx
here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, 'ladder.lean.txt')).read()
M = int(re.search(r'def M : ℕ := (\d+)', src).group(1))
S = nx.from_graph6_bytes(open(os.path.join(here, 'data', 'sr251256.g6')).read().split()[0].encode())
ok = all(((M >> (25 * i + j)) & 1) == int(S.has_edge(i, j)) for i in range(25) for j in range(25))
print('literal M = McKay srg(25,12,5,6) graph 0:', ok, ' higher bits zero:', M >> 625 == 0)
H = S.copy(); H.remove_node(23)
H = nx.convert_node_labels_to_integers(H, ordering='sorted')
print('G24 graph6:', nx.to_graph6_bytes(H, header=False).decode().strip())
