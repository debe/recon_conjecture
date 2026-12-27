#!/usr/bin/env python3
"""r76 TAME, side check for planning (one designed graph; evidence, not a result):
does `positive conjuncts => T` (the class of C8, pointed_pair_symmetric) survive?
Design DS(seed): tau with three moved orbits {u_i, u_i'} and fixed vertices; for each orbit a pair
of fixed vertices a_i, b_i with N(a_i) = N(b_i) + {u_i, u_i'}.  The transposition (a_i b_i) is an
automorphism of G - {u_i, u_i'} that changes degrees, so the degree clause of C8 fails at every
swap pair (u_i, u_i'); under H1 the swap isomorphism of C8 exists only at such pairs
(`swap_only_tau`).  The rest of the graph is a seeded random tau-invariant filler.
Usage (repository root): PYTHONPATH=tools/search python3 dsplit.py <RD> <r75/rev dir> seed [extra]"""
import os, sys, random, itertools
RD, REV, seed = sys.argv[1], sys.argv[2], int(sys.argv[3])
extra = int(sys.argv[4]) if len(sys.argv) > 4 else 3
sys.path.insert(0, os.path.join(RD, 'r73', 'leaf')); sys.path.insert(0, REV)
sys.argv = sys.argv[:1]
import networkx as nx
from rev_check import positive, tplus, twins
from redteam_tame import tame_exists
import cand
from eval_leaf import Gr, evaluate, verdict

# vertices: u_i = 2i, u_i' = 2i+1 (i = 0,1,2); a_i = 6+i; fixed fillers 9..9+extra-1; b_i last
m = 9 + extra
tau = list(range(m + 3))
for i in range(3):
    tau[2 * i], tau[2 * i + 1] = 2 * i + 1, 2 * i
rnd = random.Random(seed)
G = nx.Graph(); G.add_nodes_from(range(m + 3))
seen = set()
for a, b in itertools.combinations(range(m), 2):
    e = frozenset((a, b))
    if e in seen: continue
    cls = {e, frozenset((tau[a], tau[b]))}
    seen |= cls
    if rnd.random() < 0.5:
        G.add_edges_from(tuple(c) for c in cls)
for i, j in itertools.combinations(range(3), 2):   # matching graph = triangle on the three orbits
    for (a, b, on) in [(2*i, 2*j, True), (2*i+1, 2*j+1, True), (2*i, 2*j+1, False), (2*i+1, 2*j, False)]:
        if on: G.add_edge(a, b)
        elif G.has_edge(a, b): G.remove_edge(a, b)
for i in range(3):                                # a_i ~ u_i, u_i'
    G.add_edge(6 + i, 2 * i); G.add_edge(6 + i, 2 * i + 1)
for i in range(3):                                # b_i := copy of a_i without u_i, u_i'
    b = m + i
    for t in list(G[6 + i]):
        if t not in (2 * i, 2 * i + 1):
            G.add_edge(b, t)
n = G.number_of_nodes()
assert all(G.has_edge(tau[a], tau[b]) for a, b in G.edges())
for i in range(3):
    assert set(G[6 + i]) ^ set(G[m + i]) == {2 * i, 2 * i + 1}
out, taus = positive(G, 'D')
if not out['C2']:
    Gc = nx.complement(G)
    bad = [(a, b, 'G') for a, b in itertools.combinations(range(n), 2) if nx.shortest_path_length(G, a, b) > 2] + [(a, b, 'Gc') for a, b in itertools.combinations(range(n), 2) if nx.shortest_path_length(Gc, a, b) > 2]
    print('   far pairs', bad[:8])
if not out['ok']:
    print('DS seed', seed, 'positives fail', {k: out[k] for k in ('conn','coconn','C2','C15','C16')}); sys.exit()
print('DS seed', seed, 'n', n, 'm', G.number_of_edges(), 'g6', nx.to_graph6_bytes(G, header=False).decode().strip())
print('positive conjuncts', out, 'twins', twins(G))
if out['ok']:
    res = evaluate(Gr(n, list(G.edges()), 'DS'), budget=900)
    print('r44 conjunct values (True = leaf conjunct holds):', {k: res[k][0] for k in res if not k.startswith('_')})
    for k in ('PP', 'SW', 'TW', 'PH'):
        print('  ', k, res[k])
    if os.environ.get('DS_FULL'):
        print('reviewer transcription: Tplus witnesses', tplus(G)[:2], ' tame triple', tame_exists(G))
