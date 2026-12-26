#!/usr/bin/env python3
"""Round-59 audit: decide the PC+ (`slice_determined`) clause EXACTLY at given pairs of given
explicit graphs.  Not an enumeration of graphs: the witnesses are the archived side-class
witnesses of rounds 51-57 (G9, G10, W1, W2).

Lean text of the PC+ clause at (u, v) (a conjunct of every leaf on this line, negated):
  forall K : SimpleGraph (Fin n),
    (exists sigma : Fin n ~ Fin n, forall x, deg_G x = deg_K (sigma x) and nbrsum_G x = nbrsum_K (sigma x))
    -> (forall r s, r != s -> G - {r,s} ~ G - {u,v} ->
          #{(p1,p2) | p1 != p2, exists e : K - p1 ~ G - r, e p2 = s}
        = #{(p1,p2) | p1 != p2, exists e : G - p1 ~ G - r, e p2 = s})
    -> #{(p1,p2) | p1 != p2, K - {p1,p2} ~ G - {u,v}} = #{same for G}
    -> G ~ K.
Exact finite reduction used here (each step is elementary; none is compiled):
  (i)  #{(p1,p2) | exists e : K-p1 ~ G-r, e p2 = s} = #{p1 | K-p1 ~ G-r} * |orbit of s under Aut(G-r)|,
       so the pointed hypothesis at (r,s) is "card type G-r has the same multiplicity in K and G".
  (ii) (r,s) = (u,v) is in the class with G-count >= 1, so every K meeting the hypotheses has a card
       K - p1 ~ G - u; hence K ~ K_N := (G - u) + u joined to N for some N subset V - {u}, and
       |N| = deg_G u by the edge count (sum of degrees).  All hypotheses and the conclusion are
       isomorphism invariant in K.  So PC+(u,v) <=> for all such N: hyps(K_N) -> K_N ~ G.
A PHANTOM at (u,v) is an N with hyps(K_N) and K_N not ~ G.  The leaf needs a phantom at EVERY pair.
"""
import itertools, os, sys
from collections import Counter
import networkx as nx
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), *(['..'] * 3), 'tools', 'search'))
from small_graphs import canon


def mk(n, edges):
    g = nx.Graph(); g.add_nodes_from(range(n)); g.add_edges_from(edges); return g


def dsig(g):
    return Counter((g.degree(x), sum(g.degree(y) for y in g[x])) for x in g)


def minus(g, S):
    h = g.copy(); h.remove_nodes_from(S); return nx.convert_node_labels_to_integers(h)


class Ctx:
    def __init__(self, g):
        self.g, self.n = g, g.number_of_nodes()
        self.card = {x: canon(minus(g, [x])) for x in g}
        self.cardmult = Counter(self.card.values())
        self.two = {}
        for a, b in itertools.combinations(range(self.n), 2):
            self.two[(a, b)] = self.two[(b, a)] = canon(minus(g, [a, b]))
        self.sig = dsig(g)
        self.cg = canon(g)

    def pc_at(self, u, v, stop_at_first=True):
        g, n = self.g, self.n
        X = self.two[(u, v)]
        cls = [p for p in self.two if self.two[p] == X]          # ordered pairs, p1 != p2
        need = {self.card[r] for (r, s) in cls}                  # card types whose multiplicity is pinned
        cnt2 = len(cls)
        base = g.copy(); base.remove_edges_from([(u, y) for y in list(g[u])])
        others = [x for x in range(n) if x != u]
        phantoms, tested = [], 0
        for N in itertools.combinations(others, g.degree(u)):
            K = base.copy(); K.add_edges_from((u, y) for y in N)
            if dsig(K) != self.sig:
                continue
            kc = Counter(canon(minus(K, [x])) for x in K)
            if any(kc[t] != self.cardmult[t] for t in need):
                continue
            c2 = sum(1 for a, b in itertools.permutations(range(n), 2) if canon(minus(K, [a, b])) == X)
            if c2 != cnt2:
                continue
            tested += 1
            if canon(K) != self.cg:
                phantoms.append(N)
                if stop_at_first:
                    break
        return phantoms, tested, len(cls)


def report(name, g, pairs=None):
    c = Ctx(g)
    n = c.n
    print(f'== {name}: n={n}, m={g.number_of_edges()}')
    pairs = pairs or list(itertools.combinations(range(n), 2))
    holds = []
    for (u, v) in pairs:
        ph, tested, k = c.pc_at(u, v)
        status = 'PC+ HOLDS' if not ph else f'phantom N={ph[0]}'
        if not ph:
            holds.append((u, v))
        print(f'  pair {(u, v)}: class size {k}, K passing hyps {tested}: {status}')
    print(f'  PC+ holds at {len(holds)} of {len(pairs)} pairs tested: {holds}')
    return holds


if __name__ == '__main__':
    G9 = mk(9, [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5)] + [(8, i) for i in range(6)]
            + [(6, 1), (6, 4), (6, 5), (7, 0), (7, 3), (7, 5)])
    G10 = nx.convert_node_labels_to_integers(nx.from_graph6_bytes(b'I{OaSf{Fo'))
    X1 = [(0, 1), (0, 2), (1, 2), (1, 3), (3, 4), (2, 5)]
    W1 = mk(12, [(2 * i + e, 2 * j + (e ^ 1)) for (i, j) in X1 for e in (0, 1)])
    which = sys.argv[1:] or ['G9', 'G10', 'W1']
    graphs = {'G9': G9, 'G10': G10, 'W1': W1}
    if 'W2' in which:
        graphs['W2'] = nx.convert_node_labels_to_integers(nx.from_graph6_bytes(b'R?Ku]YiTTIJOe[XkQuBR_ooB?~@eEO'))
    for w in which:
        report(w, graphs[w])
