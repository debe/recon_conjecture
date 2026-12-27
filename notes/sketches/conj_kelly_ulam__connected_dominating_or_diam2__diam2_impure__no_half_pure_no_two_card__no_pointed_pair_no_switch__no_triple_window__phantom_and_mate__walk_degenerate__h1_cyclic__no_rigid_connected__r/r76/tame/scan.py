#!/usr/bin/env python3
"""r76 TAME: members of the designed family CE(N, C) = Cay(Z_N, C) + edge {0,1}  (variant `added`:
1 not in C, 2 in C)  or  Cay(Z_N, C) - edge {0,1}  (variant `removed`: 1 in C, 2 in C; the control
variant in which the pair (x*, s) = (2, 0) escapes).  For each connection set with both diameters 2
and the five positive conjuncts (reviewer's transcription, r75/rev/rev_check.py `positive`) it
prints the TameTriple and W3 verdicts.  A parameter scan inside one designed family, used to pick
explicit witnesses; not a search over graphs.  Evidence, not a result.
Usage: python3 scan.py <r75/rev dir> N LIMIT [added|removed]"""
import sys, itertools, os
REV = sys.argv[1]; N = int(sys.argv[2]); LIM = int(sys.argv[3])
VAR = sys.argv[4] if len(sys.argv) > 4 else 'added'
sys.path.insert(0, REV); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from rev_check import positive, diam_le2
from redteam_tame import tame_exists
sys.argv = [sys.argv[0], REV]
from circ import circ, w3_exists

halfs = list(range(1, N // 2 + 1))
found = 0
for k in range(2, N // 2 + 1):
    for half in itertools.combinations(halfs, k):
        if 2 not in half or ((1 in half) != (VAR == 'removed')):
            continue
        C = sorted(set(half) | {(-c) % N for c in half})
        G = circ(N, C, [(0, 1)])
        if not (diam_le2(G) and diam_le2(nx.complement(G))):
            continue
        out, taus = positive(G, 'D')
        if not out['ok']:
            continue
        t = tame_exists(G)
        w, st = w3_exists(G)
        print('N', N, 'half', half, 'edge {0,1}', VAR, '|Aut|', out['|Aut|'], 'TameTriple', t, 'W3', w,
              'g6', nx.to_graph6_bytes(G, header=False).decode().strip(), flush=True)
        found += 1
        if found >= LIM:
            sys.exit()
print('N', N, VAR, 'members found', found)
