"""Pairs G != K, 3 <= n <= 8, equal degree sequence, every card of G is a card of K (as sets of
isomorphism types). Script evidence for the lemma behind SchurianNoRung2All only."""
import sys, os
from multiprocessing import Pool
from collections import defaultdict
import networkx as nx
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), *['..'] * 5, 'tools', 'search'))
from small_graphs import canon, g6, _atlas

def ext(G):
    out = {}
    n = G.number_of_nodes(); H0 = nx.convert_node_labels_to_integers(G)
    for m in range(1 << n):
        H = H0.copy(); H.add_node(n); H.add_edges_from((n, i) for i in range(n) if m >> i & 1)
        # new vertex of maximum degree: every graph arises this way
        if H.degree(n) == max(d for _, d in H.degree()): out[canon(H)] = H
    return list(out.items())

def data(G):
    return (g6(nx.convert_node_labels_to_integers(G)), tuple(sorted(d for _, d in G.degree())),
            frozenset(canon(G.subgraph([x for x in G if x != v]).copy()) for v in G))

def run(n, p):
    if n <= 7: gs = list(_atlas(n))
    else:
        d = {}
        for part in p.imap_unordered(ext, _atlas(7), 8): d.update(part)
        gs = list(d.values())
    ds = p.map(data, gs, 32)
    inv = defaultdict(set)
    for i, (_, g, c) in enumerate(ds):
        for x in c: inv[(g, x)].add(i)
    hits = [(ds[i][0], ds[j][0], len(ds[i][2]), len(ds[j][2]), ds[i][1]) for i in range(len(ds))
            for j in set.intersection(*(inv[(ds[i][1], x)] for x in ds[i][2])) - {i}]
    print('n', n, 'graphs', len(gs), 'ordered pairs', len(hits), flush=True)
    for h in hits[:15]: print('  ', h, flush=True)

if __name__ == '__main__':
    with Pool(10) as p:
        for n in map(int, sys.argv[1:]): run(n, p)
