"""Chain structure of card maps at the blind holes of the MOSTBLIND witnesses (own loader, networkx VF2).
For each blind hole u and each card map f : K - u -> G - u (first LIM maps): widow image b = f(tau u),
c = f^-1(tau u), whether b, c are tau-fixed, and the number of tears off {u, tau u, c, tau c}
(points z with f(tau z) != tau f(z)).  Also: does the hole pair have a matching neighbour.
usage: tc_chain.py <witness> [LIM]"""
import sys, itertools, collections
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
L = dict(l.split(' ', 1) for l in open(sys.argv[1]).read().strip().split('\n'))
LIM = int(sys.argv[2]) if len(sys.argv) > 2 else 200
n = int(L['n']); tau = list(map(int, L['tau'].split())); names = L['names'].split() if 'names' in L else [str(v) for v in range(int(L['n']))]
E = {frozenset(map(int, e.split('-'))) for e in L['edges'].split()}
Q = [tuple(map(int, e.split('-'))) for e in L['Q'].split()]
G = [[int(frozenset((x, y)) in E) for y in range(n)] for x in range(n)]
assert all(G[tau[x]][tau[y]] == G[x][y] for x in range(n) for y in range(n))
K = [r[:] for r in G]
for (p, q) in Q:
    for x in (p, tau[p]):
        for y in (q, tau[q]):
            K[x][y] = K[y][x] = G[x][tau[y]]
def gr(A, u):
    H = nx.Graph(); H.add_nodes_from(v for v in range(n) if v != u)
    H.add_edges_from((x, y) for x in range(n) for y in range(x) if A[x][y] and u not in (x, y)); return H
def match(a):
    return [names[j] for j in range(n) if j not in (a, tau[a]) and tau[j] != j and G[a][j] != G[a][tau[j]]]
for u in range(n):
    if tau[u] == u: continue
    a = tau[u]
    gm = GraphMatcher(gr(K, u), gr(G, u))
    st = collections.Counter(); k = 0
    for m in gm.isomorphisms_iter():
        k += 1
        f = dict(m); b = f[a]; c = next(x for x in f if f[x] == a)
        off = [z for z in f if z not in (a, c, tau[c]) and tau[z] != u and f[tau[z]] != tau[f[z]]]
        st[(names[b], 'b fixed' if tau[b] == b else 'b moved', names[c], 'c fixed' if tau[c] == c else 'c moved',
            'pinned' if b == a else 'unpinned', 'tears off chain: %d' % len(off))] += 1
        if k >= LIM: break
    if k:
        print('hole', names[u], 'matching neighbours of the pair:', match(a), ' card maps seen:', k)
        for key, v in sorted(st.items(), key=str): print('    ', v, key)
