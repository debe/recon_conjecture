# Control for notebook.md (Claims 4, 6, 7, Theorem 8): ONE hand-built tower graph. No enumeration.
# X: 21 vertices t_i,u_i,w_i (i mod 7), edges t_i t_{i+1}, t_i u_i, u_i t_{i+1}, u_i w_i, w_i t_{i+3}, w_i w_{i+1}.
# G = X + pendant c_j at t_{j-1}, j = 1..L (L = 4).  p = rotation i -> i+1.
import networkx as nx, itertools, sys
k = 7; L = int(sys.argv[1]) if len(sys.argv) > 1 else 4
t = lambda i: ('t', i % k); u = lambda i: ('u', i % k); w = lambda i: ('w', i % k)
X = nx.Graph()
for i in range(k):
    X.add_edges_from([(t(i), t(i+1)), (t(i), u(i)), (u(i), t(i+1)), (u(i), w(i)), (w(i), t(i+3)), (w(i), w(i+1))])
GM = nx.algorithms.isomorphism.GraphMatcher
auts = list(GM(X, X).isomorphisms_iter())
print('|X| =', X.number_of_nodes(), ' |Aut X| =', len(auts), ' min deg =', min(dict(X.degree()).values()),
      ' images of t0:', sorted({m[t(0)] for m in auts}))
def twins(g):
    return [(a, b) for a, b in itertools.combinations(g, 2) if set(g[a]) - {b} == set(g[b]) - {a}]
c = lambda j: ('c', j)
def tower(js):
    g = X.copy()
    for j in js: g.add_edge(c(j), t(j - 1))
    return g
G = tower(range(1, L + 1)); x, y, a = c(L), c(1), c(L - 1)
print('n =', G.number_of_nodes(), ' twins in G:', twins(G), ' |Aut G| =', sum(1 for _ in GM(G, G).isomorphisms_iter()))
def sub(g, *vs):
    h = g.copy(); h.remove_nodes_from(vs); return h
F = sub(G, x); J = sub(G, x, y)
print('G-x iso G-y:', nx.is_isomorphic(F, sub(G, y)), ' |Aut F| =', sum(1 for _ in GM(F, F).isomorphisms_iter()),
      ' |Aut J| =', sum(1 for _ in GM(J, J).isomorphisms_iter()))
Jpairs = [(p, q) for p, q in itertools.combinations(G, 2) if nx.is_isomorphic(sub(G, p, q), J)]
print('J-pairs of G:', Jpairs)
Fv = [v for v in G if nx.is_isomorphic(sub(G, v), F)]
print('F-vertices of G:', Fv, ' J-vertices of F:', [v for v in F if nx.is_isomorphic(sub(F, v), J)])
# the four families of Claim 7 with Aut(J) trivial: one candidate each
def ext(N):
    h = F.copy(); h.add_node('x*'); h.add_edges_from(('x*', v) for v in N); return h
pi = next(GM(sub(F, a), sub(F, y)).isomorphisms_iter())        # F-a -> F-y
pinv = {v: k_ for k_, v in pi.items()}
d = G.degree(x)
def fam(base, pivot):
    N = set(base);  
    if len(N) < d: N.add(pivot)
    return N
cands = {'I  (a,y)': fam({pi[v] for v in F[a]}, y), 'II (y,a)': fam({pinv[v] for v in F[y]}, a),
         'III(a,a)': fam(set(F[a]), a), 'IV (y,y)': fam(set(F[y]), y)}
def deck(g):
    return sorted(nx.weisfeiler_lehman_graph_hash(sub(g, v), iterations=4) for v in g)
for name, N in cands.items():
    H = ext(N)
    print(name, 'N\' =', sorted(N), ' iso G:', nx.is_isomorphic(H, G), ' twins:', twins(H), ' same WL-deck:', deck(H) == deck(G))
