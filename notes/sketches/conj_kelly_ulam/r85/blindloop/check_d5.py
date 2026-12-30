#!/usr/bin/env python3
"""Round 85 BLINDLOOP.  Second, separately written check of a witness file (n / tau / edges).
Shares no code with bl.py or design5.py.  Uses networkx VF2 for all isomorphism tests (no prescribed
maps) and exact rational arithmetic for H1.
Checks: tau is an involutive automorphism of G; K = G with the block P0P1 swapped is tau-invariant and a
local twist; degree window [2, n-3]; G and its complement connected, diameters; H1 (exact);
the matching graph M and the closed walk; which vertices x have K - x iso G - x; K not iso G.
usage: check_d5.py <witness> [a_pair_rep c_pair_rep]"""
import sys, itertools
from fractions import Fraction
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
lines = dict(l.split(' ', 1) for l in open(sys.argv[1]).read().strip().split('\n'))
n = int(lines['n']); tau = list(map(int, lines['tau'].split()))
E = {frozenset(map(int, e.split('-'))) for e in lines['edges'].split()}
pa = int(sys.argv[2]) if len(sys.argv) > 2 else 0
pc = int(sys.argv[3]) if len(sys.argv) > 3 else 2
adj = lambda S, x, y: frozenset((x, y)) in S
assert all(tau[tau[v]] == v for v in range(n)), 'tau not an involution'
assert all(adj(E, tau[x], tau[y]) == adj(E, x, y) for x in range(n) for y in range(x)), 'tau not an automorphism'
Pa, Pc = {pa, tau[pa]}, {pc, tau[pc]}
assert len(Pa) == 2 and len(Pc) == 2 and not Pa & Pc
blockE = {frozenset((x, y)) for x in Pa for y in Pc}
EK = (E - blockE) | {frozenset((x, tau[y])) for x in Pa for y in Pc if adj(E, x, y)}
assert all(adj(EK, tau[x], tau[y]) == adj(EK, x, y) for x in range(n) for y in range(x))
print('block edges in G:', sorted(tuple(sorted(e)) for e in E & blockE), ' in K:', sorted(tuple(sorted(e)) for e in EK & blockE))
def graph(S):
    g = nx.Graph(); g.add_nodes_from(range(n)); g.add_edges_from(tuple(e) for e in S); return g
G, K = graph(E), graph(EK)
deg = [G.degree(v) for v in range(n)]
print('n =', n, ' edges =', len(E), ' degrees min/max =', min(deg), max(deg), ' window [2, n-3]:', min(deg) >= 2 and max(deg) <= n - 3)
Gc = nx.complement(G)
print('G connected:', nx.is_connected(G), 'diam', nx.diameter(G) if nx.is_connected(G) else None,
      ' complement connected:', nx.is_connected(Gc), 'diam', nx.diameter(Gc) if nx.is_connected(Gc) else None)
# exact H1: walk vectors and degree-class indicators span the tau-invariant functions
orbs = sorted({min(v, tau[v]) for v in range(n)})
rows = []; w = [Fraction(1)] * n
nb = [[q for q in range(n) if adj(E, p, q)] for p in range(n)]
for _ in range(n):
    rows.append([w[o] for o in orbs]); w = [sum(w[q] for q in nb[p]) for p in range(n)]
for d in set(deg): rows.append([Fraction(int(deg[o] == d)) for o in orbs])
def rank(M):
    M = [r[:] for r in M]; rk = 0
    for c in range(len(M[0])):
        p = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        for i in range(rk + 1, len(M)):
            if M[i][c] != 0:
                f = M[i][c] / M[rk][c]; M[i] = [x - f * y for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk
rk = rank(rows)
print('tau-orbits:', len(orbs), ' rank of walk+degree span on orbits:', rk, ' H1:', rk == len(orbs))
# matching graph on moved pairs
pairs = [o for o in orbs if tau[o] != o]
M = nx.Graph(); M.add_nodes_from(pairs)
for i, j in itertools.combinations(pairs, 2):
    if adj(E, i, j) != adj(E, i, tau[j]): M.add_edge(i, j)
ia, ic = min(Pa), min(Pc)
print('M: pairs', len(pairs), 'edges', M.number_of_edges(), ' block P_a P_c is an M-edge:', M.has_edge(ia, ic))
M2 = M.copy(); M2.remove_edge(ia, ic)
if nx.has_path(M2, ia, ic):
    p = nx.shortest_path(M2, ia, ic)
    print('shortest closed M-walk through the twisted block: length', len(p), 'pairs', p, '(odd number of twisted blocks: 1)')
    print('common M-neighbours of the two pairs:', sorted(set(M[ia]) & set(M[ic])))
else: print('the twisted block is a bridge of M')
def card(g, x): h = g.copy(); h.remove_node(x); return h
blind = [x for x in range(n) if GraphMatcher(card(K, x), card(G, x)).is_isomorphic()]
print('vertices x with K - x iso G - x:', blind)
print('K iso G:', GraphMatcher(K, G).is_isomorphic())
print('|Aut G| =', sum(1 for _ in GraphMatcher(G, G).isomorphisms_iter()), ' |Aut K| =', sum(1 for _ in GraphMatcher(K, K).isomorphisms_iter()))
