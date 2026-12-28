#!/usr/bin/env python3
"""r77 PCPOS: designed graph DT(seed, extra): a double-twin gadget at ONE pair of tau-fixed vertices
(u, v), inside a seeded random tau-invariant filler (as r76 DS).  Evidence only.
Gadget (handoff section 4): fixed vertices a, a', b, b' with
   N(a) = Ca + {u, v},  N(a') = Ca,  N(b) = Cb + {u},  N(b') = Cb + {v},  |Ca| = |Cb|,
   sum of degrees over Ca = sum over Cb,  Ca != Cb.
rho = (a a')(b b') is an automorphism of G - {u, v}; K = G - ua - ub + ua' + ub' has the profile of G.
Usage (repository root): python3 dt.py <r75/rev dir> seed extra"""
import os, sys, random, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, sys.argv[1])
import networkx as nx
from rev_check import positive
from pcpos_eval import screen, to_g6
from lit_check import not_pcat_witness, reext


def build(seed, extra):
    # moved: x_i = 2i, x_i' = 2i+1 (i < 3); fixed fillers 6..6+extra-1; then u, v, a, a', b, b'
    m = 6 + extra
    u, v, a, a2, b, b2 = m, m + 1, m + 2, m + 3, m + 4, m + 5
    n = m + 6
    tau = list(range(n))
    for i in range(3):
        tau[2 * i], tau[2 * i + 1] = 2 * i + 1, 2 * i
    rnd = random.Random(seed)
    G = nx.Graph(); G.add_nodes_from(range(n))
    seen = set()
    for x, y in itertools.combinations(range(m + 2), 2):      # filler on moved + fixed fillers + u, v
        e = frozenset((x, y))
        if e in seen: continue
        cls = {e, frozenset((tau[x], tau[y]))}
        seen |= cls
        if rnd.random() < 0.5:
            G.add_edges_from(tuple(c) for c in cls)
    for i, j in itertools.combinations(range(3), 2):           # matching graph = triangle
        for (x, y, on) in [(2*i, 2*j, True), (2*i+1, 2*j+1, True), (2*i, 2*j+1, False), (2*i+1, 2*j, False)]:
            if on: G.add_edge(x, y)
            elif G.has_edge(x, y): G.remove_edge(x, y)
    # Ca, Cb: tau-invariant subsets of the filler part (not u, v), same size
    units = [(0, 1), (2, 3), (4, 5)] + [(f,) for f in range(6, m)]
    while True:
        Ca = set(x for t in units if rnd.random() < 0.5 for x in t)
        Cb = set(x for t in units if rnd.random() < 0.5 for x in t)
        if Ca != Cb and len(Ca) == len(Cb) and len(Ca) >= 2: break
    for x in Ca: G.add_edge(a, x); G.add_edge(a2, x)
    for x in Cb: G.add_edge(b, x); G.add_edge(b2, x)
    G.add_edges_from([(a, u), (a, v), (b, u), (b2, v)])
    assert all(G.has_edge(tau[x], tau[y]) for x, y in G.edges())
    ok = sum(G.degree(x) for x in Ca) == sum(G.degree(x) for x in Cb)
    return G, (u, v, a, a2, b, b2), ok


if __name__ == '__main__':
    seed, extra = int(sys.argv[2]), int(sys.argv[3])
    G, (u, v, a, a2, b, b2), ok = build(seed, extra)
    print(f'DT(seed={seed}, extra={extra}) n={G.number_of_nodes()} m={G.number_of_edges()} g6={to_g6(G)} degree-sum condition: {ok}')
    out, taus = positive(G, 'D')
    print('   positive conjuncts:', out, 'H1 involutions:', taus)
    if ok and out['ok']:
        N = (set(G[u]) - {a, b}) | {a2, b2}
        K = reext(G, u, N)
        print(f'   gadget pair (u,v)=({u},{v}); a,a\',b,b\' = {a},{a2},{b},{b2}; phantom N(u) = {sorted(N)}; K g6={to_g6(K)}')
        not_pcat_witness(G, K, u, v)
        if '--screen' in sys.argv:
            screen(f'DT({seed},{extra})', G)
