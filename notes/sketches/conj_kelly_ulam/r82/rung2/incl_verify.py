"""Second check of the n = 8 card-inclusion pairs: networkx VF2 only, exact integer walks."""
import networkx as nx, numpy as np
from networkx.algorithms.isomorphism import GraphMatcher
P = [('Gh_gKc','GPq?jC'),('GPq?jG','GPq?jC'),('GhNvS{','Gb]lm['),('Gb]lnc','Gb]lm[')]
def prof(G):
    n = len(G); A = nx.to_numpy_array(G, nodelist=range(n), dtype=object).astype(object)
    A = np.array([[int(x) for x in r] for r in A], dtype=object); M = np.array([[int(i==j) for j in range(n)] for i in range(n)], dtype=object)
    out = [[] for _ in range(n)]
    for _ in range(2*n):
        for v in range(n): out[v].append((M[v][v], sum(M[v])))
        M = M.dot(A)
    return [tuple(x) for x in out]
def card(G, v): return G.subgraph([x for x in G if x != v])
for a, b in P:
    G, K = (nx.from_graph6_bytes(s.encode()) for s in (a, b)); n = len(G)
    pg, pk = prof(G), prof(K)
    m = [[w for w in range(n) if nx.is_isomorphic(card(G, v), card(K, w))] for v in range(n)]
    tied = [[w for w in m[v] if pg[v] == pk[w]] for v in range(n)]
    aut = lambda X: [tuple(f[i] for i in range(n)) for f in GraphMatcher(X, X).isomorphisms_iter()]
    print(a, '->', b, '| iso', nx.is_isomorphic(G, K), '| conn', nx.is_connected(G), nx.is_connected(K),
          '| diam', [nx.diameter(X) if nx.is_connected(X) else None for X in (G, nx.complement(G), K, nx.complement(K))],
          '| profile multisets equal', sorted(pg) == sorted(pk), '| cospectral', all(sum(p[k][0] for p in pg) == sum(p[k][0] for p in pk) for k in range(2*n)))
    print('   edges', sorted(map(tuple, map(sorted, G.edges()))), '\n        ', sorted(map(tuple, map(sorted, K.edges()))))
    print('   G card v -> matching K cards', m); print('   with equal walk profile        ', tied)
    print('   distinct profiles', len(set(pg)), len(set(pk)), '|Aut|', len(aut(G)), len(aut(K)))
