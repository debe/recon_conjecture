#!/usr/bin/env python3
"""r77 PCPOS: parameter scan inside ONE designed family (not a search over graphs):
CE(N, C, s) = Cay(Z_N, C) with the pair {0, s} toggled, tau(t) = s - t  (the r76 CE family, all s).
For each member with the positive D conjuncts (reviewer transcription `positive`), report the
number of ordered pairs with TwoCardDetP (= OrbP under H1) and with PCat (evaluator 1).
Usage (repository root): python3 fam_ce.py <r75/rev dir> N [N ...]"""
import itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, sys.argv[1])
import networkx as nx
from rev_check import positive
from pcpos_eval import screen, to_g6
import io, contextlib

def circ(N, C, s):
    G = nx.Graph(); G.add_nodes_from(range(N))
    for a in range(N):
        for c in C:
            G.add_edge(a, (a + c) % N)
    if G.has_edge(0, s): G.remove_edge(0, s)
    else: G.add_edge(0, s)
    return G

for N in map(int, sys.argv[2:]):
    half = list(range(1, N // 2 + 1))
    seen = set()
    for k in range(1, len(half) + 1):
        for C in itertools.combinations(half, k):
            for s in range(1, N // 2 + 1):
                G = circ(N, C, s)
                out, taus = positive(G, 'D')
                if not out['ok']: continue
                key = nx.weisfeiler_lehman_graph_hash(G, iterations=4)
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    tot, bad = screen(f'CE({N},{C},{s})', G)
                print(f'CE({N},{C},s={s}) g6={to_g6(G)} |Aut|={out["|Aut|"]} pairs={tot["pairs"]} Det={tot["det"]} '
                      f'OrbP={tot["orbp"]} PCat={tot["pc"]} notPC={tot["pairs"]-tot["pc"]}')
                sys.stdout.flush()
