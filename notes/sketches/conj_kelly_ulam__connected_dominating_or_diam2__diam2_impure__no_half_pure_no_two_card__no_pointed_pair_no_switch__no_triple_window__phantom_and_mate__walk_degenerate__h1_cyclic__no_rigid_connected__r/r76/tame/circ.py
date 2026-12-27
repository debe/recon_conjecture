#!/usr/bin/env python3
"""r76 TAME: designed adversary  G = Cay(Z_N, C) +/- one tau-invariant edge {s, tau s}.
Evaluated with the reviewer's Lean-faithful transcription (r75/rev/rev_check.py, redteam_tame.py)."""
import itertools, os, sys, random
REV = sys.argv[1]
sys.path.insert(0, REV)
import networkx as nx
from rev_check import positive, tame_at, from_g6, Classes, pcard, deg
from redteam_tame import tame_exists

def circ(N, C, toggle):
    G = nx.Graph(); G.add_nodes_from(range(N))
    for a in range(N):
        for c in C:
            G.add_edge(a, (a + c) % N)
    for (a, b) in toggle:
        if G.has_edge(a, b): G.remove_edge(a, b)
        else: G.add_edge(a, b)
    return G

def w3_exists(G):
    """W3 n G : exists (u,v,w), |T1| < |T2| and the automorphism clause on every TT triple."""
    n = G.number_of_nodes()
    P, T = Classes(), Classes()
    trip = list(itertools.permutations(range(n), 3))
    pc = {t: P.cid(pcard(G, {t[0]}, [t[1], t[2]])) for t in trip}
    tc = {t: T.cid(pcard(G, {t[0], t[1]}, [t[2]])) for t in trip}
    byp, byt = {}, {}
    for t in trip:
        byp.setdefault(pc[t], []).append(t); byt.setdefault(tc[t], []).append(t)
    from networkx.algorithms.isomorphism import GraphMatcher
    cache = {}
    def aut_ok(x, y, z):
        if (x, y, z) not in cache:
            Nx = set(G[x]); H = pcard(G, {x, y}, [z]); ok = True
            for g in GraphMatcher(H, H, node_match=lambda a, b: a['m'] == b['m']).isomorphisms_iter():
                if not (all((g[s] in Nx) == (s in Nx) for s in g) or all(deg(G, g[s]) == deg(G, s) for s in g)):
                    ok = False; break
            cache[(x, y, z)] = ok
        return cache[(x, y, z)]
    stats = {'classes': 0, 'count_ok': 0}
    for c, T2 in byp.items():
        stats['classes'] += 1
        u, v, w = T2[0]
        mates = {pc[(y, x, z)] for (x, y, z) in T2}
        a, dv = G.has_edge(u, v), deg(G, v)
        def window(p1):
            d = deg(G, p1)
            return (d + 1 == dv or d == dv) if a else (d == dv or d == dv + 1)
        T1 = [t for t in byt[tc[(u, v, w)]] if window(t[0]) and pc[t] not in mates]
        if not len(T1) < len(T2):
            continue
        stats['count_ok'] += 1
        if all(aut_ok(*t) for t in T2):
            return (u, v, w, len(T1), len(T2)), stats
    return None, stats

if __name__ == '__main__':
    N = int(sys.argv[2]); half = [int(x) for x in sys.argv[3].split(',')]
    C = sorted(set(half) | {(-c) % N for c in half})
    toggle = [(0, 1)]
    G = circ(N, C, toggle)
    out, taus = positive(G, 'D')
    print('N', N, 'C', C, 'toggle', toggle, 'm', G.number_of_edges(), 'degs', sorted(set(d for _, d in G.degree())))
    print('g6', nx.to_graph6_bytes(G, header=False).decode().strip())
    print('positive', out, 'taus', taus)
    if out['ok']:
        print('tame triple:', tame_exists(G))
        print('W3 witness:', w3_exists(G))
