#!/usr/bin/env python3
"""Round 89 DESIGN: port schemes against the two r88-review filters. Explicit named graphs only.
Filter 1: multiset of stable-colouring (1-WL) types of the cards equal. Filter 2: induced pattern counts, order <= 5."""
import sys, itertools, collections
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
sys.path.insert(0, sys.argv[1])          # r82/rung2
from graphs import named

def cr(G, table={}):
    col = {v: 0 for v in G}
    for _ in range(len(G)):
        new = {v: table.setdefault((col[v], tuple(sorted(col[u] for u in G[v]))), len(table) + 1) for v in G}
        stop = len(set(new.values())) == len(set(col.values()))
        col = new
        if stop: break
    # fixed number of extra rounds so that colour names are comparable between graphs
    for _ in range(3):
        col = {v: table.setdefault((col[v], tuple(sorted(col[u] for u in G[v]))), len(table) + 1) for v in G}
    return tuple(sorted(col.values()))
def crn(G, table={}):                    # n rounds: comparable names, always stable
    col = {v: 0 for v in G}
    for _ in range(len(G)):
        col = {v: table.setdefault((col[v], tuple(sorted(col[u] for u in G[v]))), len(table) + 1) for v in G}
    return tuple(sorted(col.values()))
def iso(A, B): return GraphMatcher(A, B).is_isomorphic()
def card(G, v): H = G.copy(); H.remove_node(v); return H
canon = {}
def pat(G, k):
    V = sorted(G, key=str); A = {(a, b) for a, b in G.edges} | {(b, a) for a, b in G.edges}
    prs = list(itertools.combinations(range(k), 2)); c = collections.Counter()
    for S in itertools.combinations(V, k): c[tuple((S[i], S[j]) in A for i, j in prs)] += 1
    out = collections.Counter()
    for key, m in c.items():
        if (k, key) not in canon:
            e = {p for p, b in zip(prs, key) if b}
            canon[k, key] = min(tuple(tuple(sorted((p[i], p[j]))) in e for i, j in prs) for p in itertools.permutations(range(k)))
        out[canon[k, key]] += m
    return out
def report(name, G, K, core):
    CG = {v: crn(card(G, v)) for v in G}; CK = {v: crn(card(K, v)) for v in K}
    deg = lambda X: sorted(d for _, d in X.degree)
    used, cov = set(), []
    for v in G:                          # greedy matching is exact: isomorphism is an equivalence relation
        for w in K:
            if w not in used and CG[v] == CK[w] and iso(card(G, v), card(K, w)):
                used.add(w); cov.append(v); break
    inter = sum((collections.Counter(CG.values()) & collections.Counter(CK.values())).values())
    sep = next((k for k in range(2, 6) if pat(G, k) != pat(K, k)), None)
    print(f"{name}: n={len(G)} |E| {G.size()},{K.size()} K~G {iso(G, K)} | holes covered (matching) {len(cov)}, of them ports "
          f"{sum(v not in core for v in cov)} of {sum(v not in core for v in G)} | CR(G)=CR(K) {crn(G) == crn(K)}; "
          f"cards with CR partner {inter} of {len(G)} | first differing pattern order <=5: {sep}", flush=True)
def c3():
    Z = nx.Graph()
    for i in range(3):
        j = (i + 1) % 3
        Z.add_edges_from([(f'a{i}', f'b{i}'), (f'b{i}', f'c{i}'), (f'c{i}', f'a{j}'), ('h', f'a{i}'), ('k', f'b{i}'), ('h', 'k')])
    return Z, [[f'a{i}'] for i in range(3)]
def parity(k):
    """core carrying exactly the even flips of k port pairs: one parity gadget, middle vertices = even subsets"""
    Z = nx.Graph()
    for i in range(k): Z.add_edges_from([(f'hub{i}', f'p{i}+'), (f'hub{i}', f'p{i}-')])
    for i in range(k - 1): Z.add_edge(f'hub{i}', f'hub{i+1}')
    Z.add_edge('t', 'hub0'); Z.add_edge('t', 'hub1'); Z.add_edge('t', 'tt')
    for r in range(0, k + 1, 2):
        for S in itertools.combinations(range(k), r):
            for i in range(k): Z.add_edge(('m', S), f'p{i}' + ('-' if i in S else '+'))
    return Z
def ports(Z, nb):
    G = Z.copy()
    for i, N in enumerate(nb):
        G.add_node(('port', i)); G.add_edges_from((('port', i), z) for z in N)
    return G
if __name__ == '__main__':
    Z, N = c3(); core = set(Z)
    report('C3 zero class (0,1,2)/(1,0,2)', ports(Z, [N[1], N[2], N[2]]), ports(Z, [N[0], N[2], N[2]]), core)
    for a, b in (('0,1,2,3', '1,0,2,3'), ('2,3,4,5', '3,2,4,5')):
        G, K = named('sel:' + a), named('sel:' + b)
        lab = lambda X: {v for v in X if not (isinstance(v, tuple) and v[0] == 'p')}
        report(f'A4 selector {a}/{b}', G, K, lab(G))
    for k in (3, 4, 5):
        Z = parity(k); core = set(Z)
        report(f'parity core k={k}', ports(Z, [[f'p{i}+'] for i in range(k)]), ports(Z, [['p0-']] + [[f'p{i}+'] for i in range(1, k)]), core)
