#!/usr/bin/env python3
"""r77 PCPOS, evaluator 2: LITERAL check of a claimed witness of `not PCat G u v`, written from
the Lean text of `PCat` / `PCprofile` / `PCpointed` / `ptdSet` / `twoSet` (r74_pcplus.lean section
R74, verbatim cuts of C11).  networkx VF2 only; no canonical-form tool, no triple enumeration, no
import of evaluator 1.  A witness is a graph K on the same vertex set with
  (1) PCprofile G K      : a bijection carrying (degree, neighbour-degree sum)
                           (<=> equality of the two multisets of pairs),
  (2) PCpointed G K u v  : for all r != s with G-{r,s} ~ G-{u,v}:
                           |{(p1,p2) : p1 != p2, exists e : K-p1 ~ G-r, e p2 = s}| = the same for G,
  (3) |{(p1,p2) : p1 != p2, K-{p1,p2} ~ G-{u,v}}| = the same for G,
  (4) not (G ~ K).
Then `PCat G u v` is false.  Evidence only, not a result."""
import itertools, sys
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher


def sub(G, removed, mark=None):
    H = G.subgraph([x for x in G if x not in removed]).copy()
    for x in H:
        H.nodes[x]['m'] = 1 if x == mark else 0
    return H


def iso(H1, H2):
    return GraphMatcher(H1, H2, node_match=lambda a, b: a['m'] == b['m']).is_isomorphic()


def prof(G):
    return sorted((G.degree(x), sum(G.degree(y) for y in G[x])) for x in G)


def ptd_count(H, G, r, s):
    n = G.number_of_nodes()
    T = sub(G, {r}, s)
    return sum(1 for p1, p2 in itertools.permutations(range(n), 2) if iso(sub(H, {p1}, p2), T))


def two_count(H, G, u, v):
    n = G.number_of_nodes()
    T = sub(G, {u, v})
    return sum(1 for p1, p2 in itertools.permutations(range(n), 2) if iso(sub(H, {p1, p2}), T))


def not_pcat_witness(G, K, u, v, verbose=True):
    n = G.number_of_nodes()
    assert u != v and set(G) == set(K) == set(range(n))
    c1 = prof(G) == prof(K)
    T = sub(G, {u, v})
    cls = [(r, s) for r, s in itertools.permutations(range(n), 2) if iso(sub(G, {r, s}), T)]
    rows = [(r, s, ptd_count(K, G, r, s), ptd_count(G, G, r, s)) for (r, s) in cls]
    c2 = all(a == b for (_, _, a, b) in rows)
    tk, tg = two_count(K, G, u, v), two_count(G, G, u, v)
    c3 = tk == tg
    c4 = not nx.is_isomorphic(G, K)
    if verbose:
        print(f'   literal ({u},{v}): (1) profile {c1}; (2) pointed {c2} on class {cls} counts {[(a, b) for (_, _, a, b) in rows]}; '
              f'(3) twoSet {tk} vs {tg} {c3}; (4) not iso {c4}  =>  not PCat: {c1 and c2 and c3 and c4}')
    return c1 and c2 and c3 and c4


def reext(G, u, N):
    K = G.copy(); K.remove_edges_from([(u, y) for y in list(G[u])]); K.add_edges_from((u, y) for y in N)
    return K
