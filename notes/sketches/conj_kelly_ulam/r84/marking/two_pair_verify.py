#!/usr/bin/env python3
"""Independent re-check of the two-pair design (does not import mlib): networkx + sympy only.
Input: the graph6 string and tau printed by two_pair.py.  One explicit graph; not a result."""
import networkx as nx, sympy as sp
from networkx.algorithms.isomorphism import GraphMatcher
G6 = 'U?}z~JayEdzItWN~d~w~~_?I??S?AA??l?@IO?J?'
TAU = [1, 0, 3, 2, 4, 6, 5, 10, 12, 11, 7, 9, 8, 13, 15, 14, 19, 21, 20, 16, 18, 17]
FRAME_E = [(0,1),(0,3),(0,4),(0,6),(0,7),(1,4),(2,3),(2,5),(2,6),(2,7),(3,7),(4,5),(4,7),(6,7)]

def h1(G, tau):
    n = G.number_of_nodes()
    A = sp.Matrix(n, n, lambda i, j: 1 if G.has_edge(i, j) else 0)
    rows = []; v = sp.ones(n, 1)
    for _ in range(n):
        rows.append(list(v)); v = A * v
    for d in set(dict(G.degree()).values()):
        rows.append([1 if G.degree(x) == d else 0 for x in range(n)])
    orbits = len({frozenset((x, tau[x])) for x in range(n)})
    return sp.Matrix(rows).rank(), orbits

def twist(G, tau, p, q):
    """swap the two matching edges of the block between the pairs of p and q"""
    K = G.copy()
    for x in (p, tau[p]):
        for y in (q, tau[q]):
            if G.has_edge(x, y): K.remove_edge(x, y)
            else: K.add_edge(x, y)
    return K

def report(name, G, tau, p, q, holes):
    n = G.number_of_nodes()
    assert all(tau[tau[x]] == x for x in range(n))
    assert all(G.has_edge(tau[x], tau[y]) == G.has_edge(x, y) for x in range(n) for y in range(n))
    blk = [G.has_edge(x, y) for x in (p, tau[p]) for y in (q, tau[q])]
    assert sum(blk) == 2 and blk[0] == blk[3], 'block is not a perfect matching'
    K = twist(G, tau, p, q)
    assert all(K.has_edge(tau[x], tau[y]) == K.has_edge(x, y) for x in range(n) for y in range(n))
    rk, orb = h1(G, tau)
    Gc = nx.complement(G)
    print(f"{name}: n={n} m={G.number_of_edges()} tau involutive automorphism of G and K: True; "
          f"rank={rk} orbits={orb} H1={rk == orb}; diam G={nx.diameter(G)} diam Gc={nx.diameter(Gc)}; "
          f"K iso G: {nx.is_isomorphic(G, K)}")
    for x in holes:
        Gx = G.copy(); Gx.remove_node(x); Kx = K.copy(); Kx.remove_node(x)
        gm = GraphMatcher(Kx, Gx)
        maps = []
        for m in gm.isomorphisms_iter():
            maps.append(m)
            if len(maps) > 20: break
        # matching neighbour of x: a pair j with x adjacent to exactly one of j, tau j
        mn = [j for j in range(n) if j not in (x, tau[x]) and G.has_edge(tau[x], j) != G.has_edge(tau[x], tau[j])]
        torn = [sorted({z, tau[z]}) for z in range(n) if maps and z not in (x, tau[x]) and z < tau[z]
                and maps[0][tau[z]] != tau[maps[0][z]]]
        print(f"   hole {x} (tau x = {tau[x]}): card K-x iso G-x: {bool(maps)}; number of card maps: {len(maps)}; "
              f"widow has a matching neighbour: {bool(mn)}; pairs torn by the first map: {torn}")
    others = [x for x in range(n) if x not in holes]
    bl = []
    for x in others:
        Gx = G.copy(); Gx.remove_node(x); Kx = K.copy(); Kx.remove_node(x)
        if nx.is_isomorphic(Gx, Kx): bl.append(x)
    print(f"   other vertices with K-x iso G-x: {bl}")

G = nx.from_graph6_bytes(G6.encode())
report('T22', G, TAU, 0, 5, [0, 1, 2, 3])
# frame substitution: 8 new vertices 22..29, frame graph FRAME_E, old vertices joined to frame 0..3
S = G.copy()
S.add_nodes_from(range(22, 30))
S.add_edges_from((22 + i, 22 + j) for i, j in FRAME_E)
S.add_edges_from((x, 22 + c) for x in range(22) for c in range(4))
report('T22* (frame)', S, TAU + list(range(22, 30)), 0, 5, [0, 1, 2, 3])
