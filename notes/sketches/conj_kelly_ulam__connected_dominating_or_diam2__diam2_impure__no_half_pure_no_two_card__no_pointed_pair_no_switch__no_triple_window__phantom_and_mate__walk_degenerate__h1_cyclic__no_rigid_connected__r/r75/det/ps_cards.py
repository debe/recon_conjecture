#!/usr/bin/env python3
"""r75 DET: idea (c) test.  For explicit H1 graphs: do cards X = G - u have pseudo-similar vertices
(p, v with X - p ~ X - v but no automorphism of X mapping p to v)?  Explicit graphs only."""
import itertools, sys
from det_probe import mk, minus, ckey, half
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
def run(name, g):
    n = g.number_of_nodes(); tot = 0; ex = []
    two = {}
    for a, b in itertools.combinations(range(n), 2):
        two[(a, b)] = two[(b, a)] = ckey(minus(g, [a, b]))
    simcount = 0
    for u in range(n):
        X = minus(g, [u])
        auts = list(itertools.islice(GraphMatcher(X, X).isomorphisms_iter(), 100000))
        orb = {x: {a[x] for a in auts} for x in X}
        for p, v in itertools.combinations([x for x in range(n) if x != u], 2):
            if two[(u, p)] == two[(u, v)]:
                if v in orb[p]: simcount += 1
                else:
                    tot += 1
                    if len(ex) < 5: ex.append((u, p, v))
    print(f'{name}: card-similar pairs inside cards: similar={simcount} pseudo-similar={tot} examples (u; p, v)={ex}')
G = {
 'W2': nx.convert_node_labels_to_integers(nx.from_graph6_bytes(b'R?Ku]YiTTIJOe[XkQuBR_ooB?~@eEO')),
 'A': nx.convert_node_labels_to_integers(nx.from_graph6_bytes(b'Q~~zx{^BwN_^?^?NoB}?^w@~oBw')),
 'K10': nx.convert_node_labels_to_integers(nx.from_graph6_bytes(b'OQ`@Wys]FByUBK?rWFp`~')),
 'half6': half(6)}
for w in sys.argv[1:]: run(w, G[w])

def cross_orbit_example():
    """A = C19^5 - v (D2, H1, cyclic MG): a card A - 0 has an automorphism sigma that maps a vertex p
    into a different tau-orbit; p and sigma p are walk-equal in the card and not in A."""
    a = G['A']
    auts = list(GraphMatcher(a, a).isomorphisms_iter())
    tau = [t for t in auts if any(t[x] != x for x in t)][0]
    X = a.copy(); X.remove_node(0)
    ax = [s for s in GraphMatcher(X, X).isomorphisms_iter() if any(s[x] != x for x in s)]
    s = ax[0]
    ex = [(p, s[p], tau[p]) for p in X if s[p] != p][:4]
    def wkv(h, k=12):
        w = {x: 1 for x in h}; out = {x: [1] for x in h}
        for _ in range(k):
            w = {x: sum(w[y] for y in h[x]) for x in h}
            for x in h: out[x].append(w[x])
        return out
    wx, wa = wkv(X), wkv(a)
    p, sp, tp = ex[0]
    print('A: |Aut(A)| =', len(auts), ' tau(0) =', tau[0], ' nontrivial automorphisms of A - 0:', len(ax))
    print('A - 0: (p, sigma p, tau p) =', ex)
    print('walk vectors (length <= 12) equal at (p, sigma p): in A - 0', wx[p] == wx[sp], '; in A', wa[p] == wa[sp],
          '; sigma p == tau p:', sp == tp)
if 'A' in sys.argv[1:]: cross_orbit_example()
