"""independent rank of the two-block relations on trees of order n (no code shared with r89/recut)."""
import sys, networkx as nx
from multiprocessing import Pool
from collections import Counter
n = int(sys.argv[1]); P = (1 << 61)-1
def rooted(adj, v, p): return '(' + ''.join(sorted(rooted(adj, u, v) for u in adj[v] if u != p)) + ')'
def canon(E):
    adj = {}
    for u, v in E: adj.setdefault(u, []).append(v); adj.setdefault(v, []).append(u)
    lay = {v: len(adj[v]) for v in adj}; left = len(adj); leaves = [v for v in adj if lay[v] == 1]
    while left > 2:
        left -= len(leaves); new = []
        for v in leaves:
            for u in adj[v]:
                lay[u] -= 1
                if lay[u] == 1: new.append(u)
            lay[v] = 0
        leaves = new
    return max(rooted(adj, v, None) for v in leaves)
def work(E):
    E = list(E); m = len(E); memo = {}; typ = {}
    for s in range(1, (1 << m)-1):
        comp = []
        for i in range(m):
            if s >> i & 1:
                u, v = E[i]; hit = [c for c in comp if u in c[0] or v in c[0]]
                comp = [c for c in comp if c not in hit]
                comp.append(({u, v}.union(*[c[0] for c in hit]), (1 << i) | sum(c[1] for c in hit)))
        t = []
        for _, b in comp:
            if b not in memo: memo[b] = canon([E[i] for i in range(m) if b >> i & 1])
            t.append(memo[b])
        typ[s] = tuple(sorted(t))
    full = (1 << m)-1
    return Counter((typ[s], typ[full ^ s]) for s in typ if typ[s] <= typ[full ^ s])
if __name__ == '__main__':
    T = [tuple(t.edges()) for t in nx.nonisomorphic_trees(n)]
    with Pool(4) as p: C = p.map(work, T, chunksize=8)
    rows = {}
    for j, c in enumerate(C):
        for k, v in c.items(): rows.setdefault(k, {})[j] = v
    piv = {}
    for r in rows.values():
        r = dict(r)
        while r:
            j = min(r)
            if j not in piv: inv = pow(r[j], P-2, P); piv[j] = {a: b*inv % P for a, b in r.items()}; break
            f = r[j]
            for a, b in piv[j].items():
                x = (r.get(a, 0) - f*b) % P
                if x: r[a] = x
                else: r.pop(a, None)
    print('n', n, 'trees', len(T), 'relations', len(rows), 'rank mod p', len(piv))
    if n == 12:
        idx = {canon(t): j for j, t in enumerate(T)}
        d = {}
        for l in open('../../r89/recut/tree_primitive_n12.txt'):
            a, *e = l.split(); d[idx[canon([tuple(map(int, x.split('-'))) for x in e])]] = int(a)
        print('filed vector: support', len(d), 'relations violated', sum(1 for r in rows.values() if sum(v*d.get(j, 0) for j, v in r.items())))
