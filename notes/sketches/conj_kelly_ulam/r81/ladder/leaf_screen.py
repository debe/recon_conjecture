#!/usr/bin/env python3
"""Screen ONE explicit graph against the diameter-2 leaf conjuncts with the round-44 evaluator
(no_h1/r44_member/eval_leaf.py; its faithfulness notes are there).  Evidence only.
usage: leaf_screen.py <graph6> [budget seconds for PH]"""
import sys, os, glob
import networkx as nx
REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', '..'))
d = glob.glob(os.path.join(REPO, 'notes', 'sketches', '*diam2_impure*__walk_degenerate__no_h1', 'r44_member'))[0]
sys.path.insert(0, d)
from eval_leaf import Gr, evaluate, verdict
G = Gr.from_nx(nx.convert_node_labels_to_integers(nx.from_graph6_bytes(sys.argv[1].encode())), 'G')
res = evaluate(G, budget=float(sys.argv[2]) if len(sys.argv) > 2 else 20, log=lambda s: print(s, flush=True))
for k, v in res.items():
    print(k, '->', str(v)[:300], flush=True)
print(verdict(res))
