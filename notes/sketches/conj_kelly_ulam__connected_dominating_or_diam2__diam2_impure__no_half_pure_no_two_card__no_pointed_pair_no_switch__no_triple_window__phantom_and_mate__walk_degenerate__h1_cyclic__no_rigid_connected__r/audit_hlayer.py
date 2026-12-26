#!/usr/bin/env python3
"""Round-59 audit: evaluate the H1-layer side classes PinX, RigidHub (h) and PinObsY (y) on the
walk_diag / wf witnesses W1, W2, W6 with the round-52 brute-force evaluator
(r52_card/review_witness.py; faithfulness in its docstring).  Explicit graphs only.
Also confirms that graph6 I{OaSf{Fo is the r52 edge list of G10 up to isomorphism."""
import os, sys
import networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'r52_card'))
sys.path.insert(0, HERE)
import review_witness as rw
from audit_profile import ALL

net = [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5)]
apex = [(8, x) for x in range(6)]
g10 = nx.Graph(net + [(6, 1), (6, 4), (6, 7), (7, 0), (7, 3)] + apex + [(9, 3), (9, 4), (9, 5), (9, 6), (9, 7)])
print('G10 graph6 matches r52 edge list:', nx.is_isomorphic(g10, nx.from_graph6_bytes(b'I{OaSf{Fo')))
for name in (sys.argv[1:] or ['W1', 'W2', 'W6']):
    G = ALL[name]()
    rw.report(name, G.n, G.edges(), verbose=False)
