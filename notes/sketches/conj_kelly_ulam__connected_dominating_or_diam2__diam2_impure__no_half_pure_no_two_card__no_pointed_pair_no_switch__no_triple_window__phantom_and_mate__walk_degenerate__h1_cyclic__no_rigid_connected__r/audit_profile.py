#!/usr/bin/env python3
"""Round-59 audit: clause profile of the archived side-class witnesses (G9: pin_x, round 51;
G10: y, round 52; W1: walk_diag, round 56; W2, W6: wf \\ walk_diag, round 57) under the round-44
leaf evaluator (no_h1/r44_member/eval_leaf.py, validated there against a literal brute-force
transcription on n <= 7).  Explicit graphs only; no enumeration.  Evidence, not a result."""
import json, os, sys, time
import networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
R44 = os.path.join(HERE, '..', HERE.split('/')[-1].split('__h1_cyclic')[0] + '__no_h1', 'r44_member')
sys.path.insert(0, R44)
from eval_leaf import Gr, evaluate, verdict

def g9():
    E = [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5)] + [(8, i) for i in range(6)] + \
        [(6, 1), (6, 4), (6, 5), (7, 0), (7, 3), (7, 5)]
    return Gr(9, E, 'G9')

def from6(s, name):
    return Gr.from_nx(nx.convert_node_labels_to_integers(nx.from_graph6_bytes(s.encode())), name)

def w1():
    X1 = [(0, 1), (0, 2), (1, 2), (1, 3), (3, 4), (2, 5)]
    return Gr(12, [(2 * i + e, 2 * j + (e ^ 1)) for (i, j) in X1 for e in (0, 1)], 'W1')

def w6():
    import ast
    src = open(os.path.join(HERE, 'r57', 'cardsign', 'witness_w6.py')).read()
    tree = ast.parse(src)
    ns = {}
    for node in tree.body:   # only the literal assignments n and EDGES of witness_w6.py
        if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name) and node.targets[0].id in ('n', 'EDGES'):
            ns[node.targets[0].id] = ast.literal_eval(node.value)
    return Gr(ns['n'], ns['EDGES'], 'W6')

ALL = {'G9': g9, 'G10': lambda: from6('I{OaSf{Fo', 'G10'), 'W1': w1,
       'W2': lambda: from6('R?Ku]YiTTIJOe[XkQuBR_ooB?~@eEO', 'W2'), 'W6': w6}

if __name__ == '__main__':
    for name in (sys.argv[1:] or list(ALL)):
        G = ALL[name]()
        res = evaluate(G, budget=600)
        v, fail, unk = verdict(res)
        short = {k: res[k][0] for k in res if not k.startswith('_')}
        print(name, 'n', G.n, '|Aut|', res['_aut'], 'time', res['_time'])
        print('  leaf-conjunct values (True = conjunct holds):', short)
        print('  verdict', v, 'fails', fail, 'undecided', unk, flush=True)
