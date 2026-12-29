#!/usr/bin/env python3
"""Leaf check for explicit rung-1 graphs G = S - v (S strongly regular from a published list, v a
vertex fixed by Aut S, found as a card class of size 1).  Uses the round-44 leaf evaluator
(no_h1/r44_member/eval_leaf.py) exactly as r81 ladder/leaf_screen.py does.  Evidence only.
usage: leafrun.py <spec> [budget]   prints one line: fixed vertex, verdict, failed conjuncts"""
import sys, os, glob
import networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', '..'))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(REPO, 'tools', 'search'))
d = glob.glob(os.path.join(REPO, 'notes', 'sketches', '*diam2_impure*__walk_degenerate__no_h1', 'r44_member'))[0]
sys.path.insert(0, d)
from eval_leaf import Gr, evaluate, verdict
from small_graphs import canon
from graphs import named
spec = sys.argv[1]
S = named(spec); N = S.number_of_nodes()
keys = {}
for w in range(N):
    H = S.copy(); H.remove_node(w)
    keys.setdefault(canon(H), []).append(w)
fixed = sorted(o[0] for o in keys.values() if len(o) == 1)
orb = sorted(len(o) for o in keys.values())
if not fixed:
    print(f"{spec}: N={N} card classes {orb}: no fixed vertex, not in the rung-1 family"); sys.exit(0)
v = fixed[0]
G = S.copy(); G.remove_node(v)
G = nx.convert_node_labels_to_integers(G)
res = evaluate(Gr.from_nx(G, 'G'), budget=float(sys.argv[2]) if len(sys.argv) > 2 else 15, log=lambda s: None)
ver, fail, unk = verdict(res)
print(f"{spec}: N={N} card classes {orb if len(orb) < 12 else str(len(orb)) + ' classes'} v={v} C0={res['C0']} verdict={ver} "
      f"in sibling classes (conjunct fails)={fail} undecided={unk} H1={res['H1'][0]}")
