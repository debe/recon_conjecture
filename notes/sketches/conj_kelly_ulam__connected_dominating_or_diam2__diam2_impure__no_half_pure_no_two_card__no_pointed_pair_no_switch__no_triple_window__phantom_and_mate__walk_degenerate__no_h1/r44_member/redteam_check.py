#!/usr/bin/env python3
"""r44 red team: independent re-derivation of selected leaf conjuncts on two near misses.

Evidence only. Written from the Lean text of the D-noH1 leaf, not from eval_leaf.py or
literal.py; it imports neither, nor tools/search/small_graphs.py. Isomorphism tests use
networkx VF2 (GraphMatcher) with node colours for marked vertices; buckets use the
networkx WL hash only as a filter (classes are always confirmed by VF2).

Checks (per graph):
  C0   G.Connected ∧ Gᶜ.Connected ∧ ∀ u v, edist ≤ 2 in G and in Gᶜ
  W3   pointed_triple_window, searched over ALL ordered triples (u,v,w); for each candidate
       T1, T2 are computed over all ordered triples, and the window condition is checked
       on EVERY element g of Stab_z(Aut(G−{x,y})) for every (x,y,z) ∈ T2 (no generators).
  T+   pointed_pair_asymmetric, over all ordered pairs; presdeg on every element.
  T    pointed_pair_symmetric, same.
  PC+  slice_determined, sufficient test: a vertex u such that no K = (G−u)+N, N ≠ N_G(u),
       |N| = deg u, has the (deg, neighbour-degree-sum) multiset of G unless K ≅ G.
  H1   (C19^5 − v only) all automorphisms by VF2, each involution tested on a rational
       basis of U^⊥ (U = walk vectors and degree-class indicators), exactly, with sympy.
Usage: python3 redteam_check.py [c19|cay|both]
"""
import sys
import itertools
import time
from collections import defaultdict
import numpy as np
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
import sympy

GRAPHS = {
    'c19': ('C19^5 - v', 'Q~~zx{^BwN_^?^?NoB}?^w@~oBw'),
    'cay': ('Cay(Z7xZ3) - v', 'SbKd[KCDZ`wCGjZ`j?eGjB[MJ?_pD[B[K'),
}


def nm(a, b):
    return a['m'] == b['m']


def card(G, removed, marks=()):
    H = G.subgraph([v for v in G if v not in removed]).copy()
    for v in H:
        H.nodes[v]['m'] = 0
    for i, v in enumerate(marks):
        H.nodes[v]['m'] = i + 1
    return H


def iso(H1, H2):
    if H1.number_of_edges() != H2.number_of_edges():
        return False
    return GraphMatcher(H1, H2, node_match=nm).is_isomorphic()


class Classes:
    def __init__(self):
        self.b = defaultdict(list)
        self.n = 0

    def cid(self, H):
        for v in H:
            H.nodes[v]['ms'] = str(H.nodes[v]['m'])
        key = nx.weisfeiler_lehman_graph_hash(H, node_attr='ms', iterations=4)
        for (i, H2) in self.b[key]:
            if iso(H, H2):
                return i
        i = self.n
        self.n += 1
        self.b[key].append((i, H))
        return i


def automorphisms(H):
    return list(GraphMatcher(H, H, node_match=nm).isomorphisms_iter())


def c0(G):
    if not nx.is_connected(G):
        return False, 'G disconnected'
    C = nx.complement(G)
    if not nx.is_connected(C):
        return False, 'complement disconnected'
    d1, d2 = nx.diameter(G), nx.diameter(C)
    return d1 <= 2 and d2 <= 2, f'diam={d1} codiam={d2}'


def run(name, g6):
    t0 = time.time()
    G = nx.from_graph6_bytes(g6.encode())
    V = sorted(G)
    n = len(V)
    deg = dict(G.degree())
    adj = {v: set(G[v]) for v in V}
    print(f'=== {name}: n={n}, m={G.number_of_edges()}, degrees={sorted(set(deg.values()))}')
    print('C0:', c0(G))

    # ---------------- pair types (literal over ordered pairs)
    P2 = list(itertools.permutations(V, 2))
    cl_pt, cl_2 = Classes(), Classes()
    pt = {p: cl_pt.cid(card(G, p[:1], p[1:])) for p in P2}
    t2 = {}
    for p in itertools.combinations(V, 2):
        t2[p] = t2[p[::-1]] = cl_2.cid(card(G, p))
    print(f'pointed-pair classes={cl_pt.n}, 2-card classes={cl_2.n}  ({time.time()-t0:.1f}s)')

    presdeg_c = {}

    def presdeg(x, y):
        k = frozenset((x, y))
        if k not in presdeg_c:
            H = card(G, (x, y))
            presdeg_c[k] = all(deg[g[z]] == deg[z] for g in automorphisms(H) for z in H)
        return presdeg_c[k]

    # T+ (pointed_pair_asymmetric)
    tplus = []
    for (u, v) in P2:
        a = G.has_edge(u, v)
        if a and not (deg[u] + 1 != deg[v] and deg[u] != deg[v]):
            continue
        if (not a) and not (deg[u] != deg[v] and deg[u] != deg[v] + 1):
            continue
        S2 = [p for p in P2 if pt[p] == pt[(u, v)]]
        R = {pt[(y, x)] for (x, y) in S2}
        S1 = [p for p in P2 if t2[p] == t2[(u, v)] and pt[p] != pt[(u, v)] and pt[p] not in R]
        if len(S1) < len(S2) and all(presdeg(x, y) for (x, y) in S2):
            tplus.append(((u, v), len(S1), len(S2)))
    print(f'T+ in class: {bool(tplus)}; witnesses {len(tplus)}; first {tplus[:3]}')

    # T (pointed_pair_symmetric)
    tsym = []
    for (u, v) in P2:
        if pt[(v, u)] != pt[(u, v)]:      # ∃ κ : G−u ≃g G−v, κ v = u
            continue
        S2 = [p for p in P2 if pt[p] == pt[(u, v)]]
        S1 = [p for p in P2 if t2[p] == t2[(u, v)] and pt[p] != pt[(u, v)]]
        if len(S1) < len(S2) and presdeg(u, v):
            tsym.append(((u, v), len(S1), len(S2)))
    print(f'T in class: {bool(tsym)}; witnesses {len(tsym)}; first {tsym[:3]}  ({time.time()-t0:.1f}s)')

    # ---------------- W3 (pointed_triple_window), literal over ordered triples
    P3 = list(itertools.permutations(V, 3))
    cl_a, cl_b = Classes(), Classes()
    tt2 = {p: cl_a.cid(card(G, p[:1], p[1:])) for p in P3}      # (G−p1; p2, p3)
    tt1 = {p: cl_b.cid(card(G, p[:2], p[2:])) for p in P3}      # (G−{p1,p2}; p3)
    m1, m2 = defaultdict(list), defaultdict(list)
    for p in P3:
        m1[tt1[p]].append(p)
        m2[tt2[p]].append(p)
    print(f'triple classes: tt2={cl_a.n}, tt1={cl_b.n}  ({time.time()-t0:.1f}s)')
    sc = {}
    stab_sizes = []

    def stabcond(x, y, z):
        if (x, y, z) not in sc:
            H = card(G, (x, y), (z,))
            Nx = adj[x] - {y}
            ok = True
            els = automorphisms(H)       # every automorphism of G−{x,y} fixing z
            stab_sizes.append(len(els))
            for g in els:
                c1 = all((g[t] in Nx) == (t in Nx) for t in H)
                c2 = all(deg[g[t]] == deg[t] for t in H)
                if not (c1 or c2):
                    ok = False
                    break
            sc[(x, y, z)] = ok
        return sc[(x, y, z)]

    w3 = []
    t1_hist = defaultdict(int)
    for t in P3:
        u, v, w = t
        T2 = m2[tt2[t]]
        R = {tt2[(y, x, z)] for (x, y, z) in T2}
        a = G.has_edge(u, v)
        dv = deg[v]
        T1 = []
        for p in m1[tt1[t]]:
            d1 = deg[p[0]]
            if a and not (d1 + 1 == dv or d1 == dv):
                continue
            if (not a) and not (d1 == dv or d1 == dv + 1):
                continue
            if tt2[p] in R:
                continue
            T1.append(p)
        t1_hist[(len(T1) < len(T2))] += 1
        if len(T1) < len(T2) and all(stabcond(*p) for p in T2):
            w3.append((t, len(T1), len(T2)))
    print(f'W3 in class: {bool(w3)}; witness triples {len(w3)} of {len(P3)}; '
          f'triples with |T1|<|T2|: {t1_hist[True]}; first {w3[:4]}; '
          f'max |Stab_z| enumerated {max(stab_sizes) if stab_sizes else None}  ({time.time()-t0:.1f}s)')

    # ---------------- PC+ sufficient test
    A = nx.to_numpy_array(G, nodelist=V, dtype=np.int64)
    dG = A.sum(1)
    sG = A @ dG
    keyG = np.sort(dG * 10000 + sG)
    pcu = []
    for u in V:
        rest = [x for x in V if x != u]
        B = A[np.ix_(rest, rest)]
        dA = B.sum(1)
        k = deg[u]
        cnt_h1, cnt_noniso = 0, 0
        combos = list(itertools.combinations(range(len(rest)), k))
        for start in range(0, len(combos), 20000):
            chunk = combos[start:start + 20000]
            S = np.zeros((len(chunk), len(rest)), dtype=np.int64)
            for i, c in enumerate(chunk):
                S[i, list(c)] = 1
            dK = dA + S                      # degrees of old vertices in K
            sK = dK @ B + S * k              # neighbour-degree sums of old vertices
            su = (S * dK).sum(1)             # neighbour-degree sum of the new vertex
            keys = np.concatenate([dK * 10000 + sK, (k * 10000 + su)[:, None]], axis=1)
            keys.sort(axis=1)
            hit = np.where((keys == keyG).all(1))[0]
            for i in hit:
                N = {rest[j] for j in chunk[i]}
                if N == adj[u]:
                    continue
                cnt_h1 += 1
                K = G.copy()
                K.remove_edges_from([(u, y) for y in adj[u]])
                K.add_edges_from([(u, y) for y in N])
                if not nx.is_isomorphic(K, G):
                    cnt_noniso += 1
        pcu.append((u, cnt_h1, cnt_noniso))
        if cnt_noniso == 0:
            break
    good = [x for x in pcu if x[2] == 0]
    print(f'PC+ sufficient test: {pcu}; in class via u={good[0][0] if good else None}  ({time.time()-t0:.1f}s)')

    # ---------------- H1 involutions (exact)
    auts = automorphisms(card(G, ()))
    rows = []
    wv = np.ones(n, dtype=object)
    Am = [[1 if G.has_edge(i, j) else 0 for j in V] for i in V]
    for _ in range(n + 1):
        rows.append(list(wv))
        wv = np.array([sum(Am[i][j] * wv[j] for j in range(n)) for i in range(n)], dtype=object)
    for d in sorted(set(deg.values())):
        rows.append([1 if deg[x] == d else 0 for x in V])
    M = sympy.Matrix(rows)
    rU = M.rank()
    basis = M.nullspace()      # rational basis of U^⊥ = integral H1 ⊗ Q
    inv = []
    for g in auts:
        if any(g[g[x]] != x for x in V):
            continue
        ok = all(b[g[x]] == -b[x] for b in basis for x in V)
        inv.append((tuple(g[x] for x in V), ok))
    print(f'|Aut(G)|={len(auts)}; rank U={rU}; dim H1={len(basis)}; involutions (incl. id): '
          f'{[(("id" if all(t[i]==i for i in range(n)) else t), ok) for t, ok in inv]}  ({time.time()-t0:.1f}s)')


if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else 'both'
    keys = ['c19', 'cay'] if which == 'both' else [which]
    for k in keys:
        run(*GRAPHS[k])
