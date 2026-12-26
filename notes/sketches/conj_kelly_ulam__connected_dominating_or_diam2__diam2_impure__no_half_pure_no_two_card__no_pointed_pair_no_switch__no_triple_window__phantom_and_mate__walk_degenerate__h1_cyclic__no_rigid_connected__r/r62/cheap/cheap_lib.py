#!/usr/bin/env python3
"""Round 62, line CHEAP: helper library (scripts only; nothing here is a result).

s'  = least s such that the rooted hom-count vectors of the connected rooted patterns on <= s vertices span the
      tau-invariant vectors (Lean: least s with `SpanBound G tau s`; disconnected patterns add nothing, a
      component without the root is a constant factor).
s_T = the same with rooted trees only (Lean: least t with `TreeSpan G tau t`; every rooted tree is isomorphic
      to an `IsTree` pattern and conversely).
Rooted counts by numpy einsum, ranks exact over Q (pmlib.rank_q).  Patterns from the networkx atlas (<= 7 vertices).
"""
import os, sys
import numpy as np, networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "r61_pm_leaf"))
from pmlib import Prof, rank_q, card_frac_separated  # noqa: E402

LET = "abcdefgh"
ATLAS = [F for F in nx.graph_atlas_g() if F.number_of_nodes() >= 1 and nx.is_connected(F)]


def rooted(A, F, root):
    n = len(A)
    if F.number_of_edges() == 0:
        return np.ones(n, dtype=np.int64)
    nodes = sorted(F.nodes()); idx = {v: LET[i] for i, v in enumerate(nodes)}
    spec = ",".join(idx[a] + idx[b] for a, b in F.edges()) + "->" + idx[root]
    return np.einsum(spec, *([A] * F.number_of_edges()), optimize=True)


def root_classes(F):
    """one root per orbit of Aut(F) (cheap invariant split, then exact check)."""
    from networkx.algorithms.isomorphism import GraphMatcher
    reps = []
    for v in F.nodes():
        ok = True
        for u in reps:
            H1 = F.copy(); H2 = F.copy()
            nx.set_node_attributes(H1, {x: int(x == v) for x in F.nodes()}, "r")
            nx.set_node_attributes(H2, {x: int(x == u) for x in F.nodes()}, "r")
            if GraphMatcher(H1, H2, node_match=lambda a, b: a["r"] == b["r"]).is_isomorphic():
                ok = False; break
        if ok:
            reps.append(v)
    return reps


def span_profile(P, smax, trees_only=False, extra_filter=None):
    """ranks of the span of rooted counts of connected patterns on <= s vertices, s = 1..smax,
    restricted to one representative per tau-orbit (all vectors are tau-invariant).  Returns list of ranks."""
    A = np.array(P.A, dtype=np.int64)
    orb = [v for v in range(P.n) if v <= P.tau[v]]
    vecs = []; ranks = []; npat = []
    cnt = 0
    for s in range(1, smax + 1):
        for F in ATLAS:
            if F.number_of_nodes() != s:
                continue
            if trees_only and F.number_of_edges() != s - 1:
                continue
            if extra_filter and not extra_filter(F):
                continue
            for root in root_classes(F):
                v = rooted(A, F, root)
                assert all(v[x] == v[P.tau[x]] for x in range(P.n))
                vecs.append([int(v[x]) for x in orb]); cnt += 1
        rk = rank_q(vecs)
        # keep a basis only (speed)
        ranks.append(rk); npat.append(cnt)
        if rk == P.orbits:
            break
    return ranks, npat


def cost(P, smax, trees_only=False):
    ranks, npat = span_profile(P, smax, trees_only)
    s = len(ranks) if ranks[-1] == P.orbits else None
    return s, ranks, npat
