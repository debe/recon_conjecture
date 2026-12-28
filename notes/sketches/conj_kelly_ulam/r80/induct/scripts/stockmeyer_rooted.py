#!/usr/bin/env python3
"""r80 INDUCT, task 4 kill test (tests the frame on tournaments, not the conjecture).

Stockmeyer's tournaments B_n, C_n of order 2^n + 1 (J. Graph Theory 1 (1977); construction from
memory, UNVERIFIED against the paper, verified here by brute force: hypomorphic, not isomorphic).
Question: is there a pair (z, z') with equal rooted decks, i.e. a bijection w -> w' of the other
vertices with (B - w, z) isomorphic to (C - w', z') as rooted tournaments?
If yes, the conclusion of the rooted step fails for tournaments, so the coloured statement one
order down fails there (the step itself is signature-generic).
"""
import sys
from collections import Counter
import networkx as nx
from networkx.algorithms.isomorphism import DiGraphMatcher, categorical_node_match

def odd(k):
    while k % 2 == 0:
        k //= 2
    return k

def A(n):
    N = 2 ** n
    D = nx.DiGraph(); D.add_nodes_from(range(1, N + 1))
    for i in range(1, N + 1):
        for j in range(1, N + 1):
            if i != j and odd(j - i) % 4 == 1:
                D.add_edge(i, j)
    return D

def ext(n, par):
    D = A(n); D.add_node(0)
    for j in range(1, 2 ** n + 1):
        if j % 2 == par: D.add_edge(0, j)
        else: D.add_edge(j, 0)
    return D

def iso(D1, D2, r1=None, r2=None):
    if r1 is None:
        return DiGraphMatcher(D1, D2).is_isomorphic()
    D1 = D1.copy(); D2 = D2.copy()   # the two cards may be the same object
    nx.set_node_attributes(D1, {v: int(v == r1) for v in D1}, 'r')
    nx.set_node_attributes(D2, {v: int(v == r2) for v in D2}, 'r')
    return DiGraphMatcher(D1, D2, node_match=categorical_node_match('r', 0)).is_isomorphic()

def classes(items, same):
    reps = []; lab = []
    for it in items:
        for k, r in enumerate(reps):
            if same(it, r): lab.append(k); break
        else:
            reps.append(it); lab.append(len(reps) - 1)
    return lab

def key(D, r=None):
    sc = tuple(sorted(d for _, d in D.out_degree()))
    return sc if r is None else (sc, D.out_degree(r))

def run(n):
    B, C = ext(n, 0), ext(n, 1)
    V = list(B.nodes)
    assert all(B.has_edge(u, v) != B.has_edge(v, u) for u in V for v in V if u != v)
    print(f"n={n} order={len(V)} iso(B,C)={iso(B, C)}")
    # plain decks
    cards = [('B', w, B.subgraph([v for v in V if v != w]).copy()) for w in V] + \
            [('C', w, C.subgraph([v for v in V if v != w]).copy()) for w in V]
    lab = classes(cards, lambda a, b: key(a[2]) == key(b[2]) and iso(a[2], b[2]))
    dB = Counter(l for l, c in zip(lab, cards) if c[0] == 'B')
    dC = Counter(l for l, c in zip(lab, cards) if c[0] == 'C')
    print(f"  hypomorphic={dB == dC}  card classes={len(set(lab))}")
    # rooted cards
    rc = [(g, w, z, D) for (g, w, D) in cards for z in D.nodes]
    rlab = classes(rc, lambda a, b: key(a[3], a[2]) == key(b[3], b[2]) and iso(a[3], b[3], a[2], b[2]))
    row = {}
    for l, (g, w, z, D) in zip(rlab, rc):
        row.setdefault((g, z), Counter())[l] += 1
    colB = sum((row[('B', z)] for z in V), Counter()); colC = sum((row[('C', z)] for z in V), Counter())
    print(f"  rooted card classes={len(set(rlab))}  column sums equal={colB == colC}")
    eq = [(z, z2) for z in V for z2 in V if row[('B', z)] == row[('C', z2)]]
    print(f"  pairs (z in B, z' in C) with equal rooted decks: {len(eq)}  e.g. {eq[:6]}")
    eqBB = [(z, z2) for z in V for z2 in V if z < z2 and row[('B', z)] == row[('B', z2)]]
    print(f"  pairs inside B with equal rooted decks: {len(eqBB)}")

for n in [int(a) for a in sys.argv[1:]] or [1, 2, 3]:
    run(n)
