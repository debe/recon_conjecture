#!/usr/bin/env python3
"""r77 PCPOS: designed graph DTS(seed, extra): the double-twin gadget at a SWAP pair (u, tau u),
inside a seeded random tau-invariant filler.  Evidence only.
Gadget (handoff section 4): a moved orbit {b, b'} matched to {u, u'} and otherwise twins,
   N(b) = Cb + {u},  N(b') = Cb + {u'};  fixed vertices a, a' with  N(a) = Ca + {u, u'},  N(a') = Ca;
   |Ca| = |Cb|, equal degree sums over Ca and Cb, Ca != Cb (both tau-invariant).
rho = (a a')(b b') is an automorphism of G - {u, u'}; K = G - ua - ub + ua' + ub'.
Usage (repository root): python3 dts.py <r75/rev dir> seed extra [--screen]"""
import os, sys, random, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, sys.argv[1])
import networkx as nx
from rev_check import positive
from pcpos_eval import screen, to_g6
from lit_check import not_pcat_witness, reext


def build(seed, extra):
    # moved orbits i = 0..4: (2i, 2i+1); orbit 0 = (u, u'), orbit 1 = (b, b'), orbits 2,3,4: MG triangle
    # fixed fillers 10..10+extra-1; then a, a'
    m = 10 + extra
    u, u2, b, b2, a, a2 = 0, 1, 2, 3, m, m + 1
    n = m + 2
    tau = list(range(n))
    for i in range(5):
        tau[2 * i], tau[2 * i + 1] = 2 * i + 1, 2 * i
    rnd = random.Random(seed)
    G = nx.Graph(); G.add_nodes_from(range(n))
    core = [0, 1] + list(range(4, m))                          # u, u', orbits 2..4, fillers
    seen = set()
    for x, y in itertools.combinations(core, 2):
        e = frozenset((x, y))
        if e in seen: continue
        cls = {e, frozenset((tau[x], tau[y]))}
        seen |= cls
        if rnd.random() < 0.5:
            G.add_edges_from(tuple(c) for c in cls)
    for i, j in itertools.combinations((2, 3, 4), 2):          # matching graph triangle on orbits 2,3,4
        for (x, y, on) in [(2*i, 2*j, True), (2*i+1, 2*j+1, True), (2*i, 2*j+1, False), (2*i+1, 2*j, False)]:
            if on: G.add_edge(x, y)
            elif G.has_edge(x, y): G.remove_edge(x, y)
    units = [(4, 5), (6, 7), (8, 9)] + [(f,) for f in range(10, m)]
    while True:
        Ca = set(x for t in units if rnd.random() < 0.5 for x in t)
        Cb = set(x for t in units if rnd.random() < 0.5 for x in t)
        if Ca != Cb and len(Ca) == len(Cb) and len(Ca) >= 2: break
    for x in Ca: G.add_edge(a, x); G.add_edge(a2, x)
    for x in Cb: G.add_edge(b, x); G.add_edge(b2, x)
    G.add_edges_from([(a, u), (a, u2), (b, u), (b2, u2)])
    assert all(G.has_edge(tau[x], tau[y]) for x, y in G.edges())
    ok = sum(G.degree(x) for x in Ca) == sum(G.degree(x) for x in Cb)
    return G, (u, u2, a, a2, b, b2), ok


if __name__ == '__main__':
    seed, extra = int(sys.argv[2]), int(sys.argv[3])
    G, (u, v, a, a2, b, b2), ok = build(seed, extra)
    out, taus = positive(G, 'D') if ok else ({'ok': False}, [])
    print(f'DTS(seed={seed}, extra={extra}) n={G.number_of_nodes()} m={G.number_of_edges()} g6={to_g6(G)} '
          f'degree-sum condition: {ok}; positive: {out["ok"]}')
    if ok and out['ok']:
        print('   positive conjuncts:', out, 'H1 involutions:', taus)
        N = (set(G[u]) - {a, b}) | {a2, b2}
        K = reext(G, u, N)
        print(f'   swap pair (u,tau u)=({u},{v}); a,a\',b,b\' = {a},{a2},{b},{b2}; phantom N(u) = {sorted(N)}; K g6={to_g6(K)}')
        not_pcat_witness(G, K, u, v)
        if '--screen' in sys.argv:
            screen(f'DTS({seed},{extra})', G)
