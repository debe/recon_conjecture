# Control for notebook.md Theorem 9'': hypotheses (i), (ii) on the card F of the two hand-built towers (L = 4).
# (i) the only pair u != v of F with F-u iso F-v is {a, y};  (ii) every automorphism of F-v fixes N_F(v), all v.
import networkx as nx, itertools
def tower(kind):
    X = nx.Graph(); c = lambda j: ('c', j); L = 4
    if kind == 'pendant':
        k = 7; t = lambda i: ('t', i % k); u = lambda i: ('u', i % k); w = lambda i: ('w', i % k)
        for i in range(k):
            X.add_edges_from([(t(i), t(i+1)), (t(i), u(i)), (u(i), t(i+1)), (u(i), w(i)), (w(i), t(i+3)), (w(i), w(i+1))])
        C0 = [('t', 0)]; D = set()
    else:
        k = 13; a = lambda i: ('a', i % k); b = lambda i: ('b', i % k)
        for i in range(k):
            X.add_edges_from((a(i), a(i + s)) for s in (1, 3, 4)); X.add_edges_from((b(i), b(i + s)) for s in (2, 5, 6))
            X.add_edges_from((a(i), b(i + r)) for r in (0, 1, 3, 9))
        C0 = [('a', 0), ('a', 1), ('a', 2), ('a', 5), ('a', 7), ('b', 0), ('b', 2), ('b', 3), ('b', 7), ('b', 11)]; D = {1}
    G = X.copy()
    for j in range(1, L + 1): G.add_edges_from((c(j), (s, (i + j - 1) % k)) for s, i in C0)
    G.add_edges_from((c(i), c(j)) for i in range(1, L + 1) for j in range(i + 1, L + 1) if j - i in D)
    return G, c(L), c(1), c(L - 1)
GM = nx.algorithms.isomorphism.GraphMatcher
for kind in ('pendant', 'diam2'):
    G, x, y, a = tower(kind); F = G.copy(); F.remove_node(x)
    cards = {}
    for v in F:
        h = F.copy(); h.remove_node(v); cards[v] = h
    key = lambda h: (h.number_of_edges(), tuple(sorted(dict(h.degree()).values())))
    sim = [(u, v) for u, v in itertools.combinations(F, 2) if key(cards[u]) == key(cards[v]) and nx.is_isomorphic(cards[u], cards[v])]
    bad = []; nontrivial = 0
    for v, h in cards.items():
        Nv = set(F[v]); cnt = 0
        for m in GM(h, h).isomorphisms_iter():
            cnt += 1
            if {m[z] for z in Nv} != Nv: bad.append(v); break
        nontrivial += cnt > 1
    print(kind, ': |F| =', len(F), ' removal-similar pairs of F:', sim, ' (a, y) =', (a, y),
          ' cards of F with a non-trivial automorphism:', nontrivial, ' vertices violating (ii):', bad)
