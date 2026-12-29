#!/usr/bin/env python3
"""Round 81, line DICHOTOMY: direct evaluation of the typed residual `PairResidual` on ONE explicit
graph (no re-attachments, no walk profiles: only 2-card isomorphisms of G).  For every ordered pair
t != s decide which clauses have a witness:
  A: an isomorphism G - t -> G - s;
  B: an automorphism of G - {t, s} keeping neither the trace of N(t) nor the trace of N(s);
  C: y != t, x != s, (x, y) != (t, s), psi : G - {t, y} -> G - {x, s} with
     some z: adj(x, psi z) != adj(t, z)  and  some z: adj(s, psi z) != adj(y, z).
Written separately from link_cases.py (which goes through re-attachments).
usage: pair_residual.py A | P4 | g6 <graph6>"""
import sys
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

def load(argv):
    if argv[1] == 'P4':
        return nx.path_graph(4)
    if argv[1] == 'A':
        G = nx.circulant_graph(19, [1, 2, 3, 4, 5]); G.remove_node(0)
        return nx.convert_node_labels_to_integers(G)
    return nx.from_graph6_bytes(argv[2].encode())

def main():
    G = load(sys.argv)
    n = G.number_of_nodes()
    V = list(range(n))
    adj = G.has_edge
    sub = {}
    def card2(a, b):
        key = (min(a, b), max(a, b))
        if key not in sub:
            H = G.subgraph([v for v in V if v not in key]).copy()
            sub[key] = (H, sorted(d for _, d in H.degree()))
        return sub[key]
    res = {}
    for t in V:
        for s in V:
            if s == t:
                continue
            hasA = nx.is_isomorphic(G.subgraph([v for v in V if v != t]), G.subgraph([v for v in V if v != s]))
            hasB = hasC = False
            for y in V:
                if y == t:
                    continue
                H1, d1 = card2(t, y)
                for x in V:
                    if x == s:
                        continue
                    isB = (x == t and y == s)
                    if (isB and hasB) or (not isB and hasC):
                        continue
                    H2, d2 = card2(x, s)
                    if d1 != d2:
                        continue
                    for psi in GraphMatcher(H1, H2).isomorphisms_iter():
                        e1 = any(adj(x, psi[z]) != adj(t, z) for z in psi)
                        e2 = any(adj(s, psi[z]) != adj(y, z) for z in psi)
                        if e1 and e2:
                            if isB: hasB = True
                            else: hasC = True
                            break
            res[(t, s)] = (hasA, hasB, hasC)
    none = sorted(p for p, r in res.items() if not any(r))
    print("n =", n, " ordered pairs:", len(res))
    print("pairs with clause A:", sum(r[0] for r in res.values()),
          " B:", sum(r[1] for r in res.values()), " C:", sum(r[2] for r in res.values()))
    print("pairs with no clause (PairResidual fails there):", len(none))
    print(none)
    print("PairResidual holds:", not none)

main()
