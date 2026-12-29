#!/usr/bin/env python3
"""Generic rung report for ONE explicit graph built from a strongly regular S (graph6 file, index).
usage: gen_run.py <file.g6> <index> <construction> [args]
  del2 a b        G = S - {a, b}
  ftwin u         G = S + a false twin of u   (new vertex joined to N(u))
  ttwin u         G = S + a true twin of u    (new vertex joined to N[u])
  pend u          G = S + a pendant vertex at u
  ext a b c ...   G = S + a vertex joined to {a, b, c, ...}
Per t: degree-feasible traces, mates (nu != N(t)), how many are isomorphic to G (VF2)."""
import sys, os
import networkx as nx
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../../tools/search'))
from lad import *
from small_graphs import canon

def main():
    lines = open(sys.argv[1]).read().split()
    S = nx.from_graph6_bytes(lines[int(sys.argv[2])].encode())
    N = S.number_of_nodes()
    c = sys.argv[3]; a = list(map(int, sys.argv[4:]))
    G = S.copy()
    if c == 'del2':
        G.remove_nodes_from(a)
    elif c == 'ftwin':
        G.add_edges_from((N, x) for x in S[a[0]])
    elif c == 'ttwin':
        G.add_edges_from((N, x) for x in list(S[a[0]]) + [a[0]])
    elif c == 'pend':
        G.add_edge(N, a[0])
    elif c == 'ext':
        G.add_edges_from((N, x) for x in a)
    names = sorted(G.nodes())
    G = nx.convert_node_labels_to_integers(G, ordering='sorted')
    A = adj_of(G); n = A.shape[0]
    cG = canon(G)
    print(f"{sys.argv[1]} #{sys.argv[2]} {c} {a}: n={n} degrees={sorted(set(A.sum(axis=1).tolist()))}")
    nontame = 0; classes = {}; unknown = 0
    for t in range(n):
        m, total = mates(A, t)
        if m is None:
            print(f"  t={t} (S-vertex {names[t]}): too many candidates"); unknown += 1; continue
        ks = [canon(nx.from_numpy_array(reattach(A, t, nu))) for nu in m]
        iso = sum(1 for k in ks if k == cG)
        for k in ks:
            if k != cG: classes.setdefault(k, set()).add(t)
        if iso < len(m): nontame += 1
        print(f"  t={t} (S-vertex {names[t]}) deg={int(A[t].sum())} candidates={total} mates={len(m)} iso-to-G={iso}")
    sizes = sorted((len(s) for s in classes.values()), reverse=True)
    print(f"vertices with a non-isomorphic mate: {nontame} of {n} (undecided {unknown}); "
          f"non-isomorphic mate classes: {len(classes)}, coverage largest first: {sizes[:8]}")

main()
