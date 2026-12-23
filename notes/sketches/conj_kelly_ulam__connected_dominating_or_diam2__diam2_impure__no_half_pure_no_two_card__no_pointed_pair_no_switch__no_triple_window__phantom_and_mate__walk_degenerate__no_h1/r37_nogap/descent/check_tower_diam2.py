# Control for notebook.md, Theorem 8 against the leaf's first three conjuncts: ONE hand-built tower.
# X on Z_13 x {a,b}: a_i ~ a_{i+s}, s in {1,3,4} (Paley 13); b_i ~ b_{i+s}, s in {2,5,6}; a_i ~ b_{i+r}, r in R.
# G = X + c_1..c_L, N(c_j) cap V' = C_0 + (j-1), c_i ~ c_j iff |i-j| in D.  p = rotation i -> i+1.
import networkx as nx, itertools, sys
k = 13; L = 4; R = (0, 1, 3, 9); D = {1}
C0 = [('a', 0), ('a', 1), ('a', 2), ('a', 5), ('a', 7), ('b', 0), ('b', 2), ('b', 3), ('b', 7), ('b', 11)]
a = lambda i: ('a', i % k); b = lambda i: ('b', i % k); c = lambda j: ('c', j)
X = nx.Graph()
for i in range(k):
    X.add_edges_from((a(i), a(i + s)) for s in (1, 3, 4))
    X.add_edges_from((b(i), b(i + s)) for s in (2, 5, 6))
    X.add_edges_from((a(i), b(i + r)) for r in R)
GM = nx.algorithms.isomorphism.GraphMatcher
nauts = lambda g: sum(1 for _ in GM(g, g).isomorphisms_iter())
print('|X| =', len(X), ' |Aut X| =', nauts(X))
G = X.copy()
for j in range(1, L + 1):
    G.add_edges_from((c(j), (s, (i + j - 1) % k)) for s, i in C0)
G.add_edges_from((c(i), c(j)) for i in range(1, L + 1) for j in range(i + 1, L + 1) if j - i in D)
x, y, aa = c(L), c(1), c(L - 1)
def sub(g, *vs):
    h = g.copy(); h.remove_nodes_from(vs); return h
Gc = nx.complement(G)
print('n =', len(G), ' diam G =', nx.diameter(G), ' diam co-G =', nx.diameter(Gc), ' |Aut G| =', nauts(G))
deg = dict(G.degree()); d = deg[x]
print('deg x, deg y =', deg[x], deg[y], ' other vertices with degree in {d-1,d,d+1}:',
      sorted((str(v), deg[v]) for v in G if v not in (x, y) and abs(deg[v] - d) <= 1))
tw = [(p, q) for p, q in itertools.combinations(G, 2) if set(G[p]) - {q} == set(G[q]) - {p}]
print('twin pairs:', tw)
F = sub(G, x); J = sub(G, x, y)
print('G-x iso G-y:', nx.is_isomorphic(F, sub(G, y)), ' |Aut F| =', nauts(F), ' |Aut J| =', nauts(J))
eJ = J.number_of_edges(); dJ = sorted(dict(J.degree()).values())
def isJ(h): return h.number_of_edges() == eJ and sorted(dict(h.degree()).values()) == dJ and nx.is_isomorphic(h, J)
print('J-pairs of G:', [(p, q) for p, q in itertools.combinations(G, 2) if isJ(sub(G, p, q))])
eF = F.number_of_edges()
print('F-vertices of G:', [v for v in G if deg[v] == d and nx.is_isomorphic(sub(G, v), F)])

# Is this graph in the leaf?  The leaf negates: some pair {u,v} has a 2-card with a unique copy in G and
# Aut(G-u-v) factorising; a pair with a unique 2-card and trivial Aut(G-u-v) is such a pair.  Test ONE pair.
u, v = ('a', 0), ('b', 5)
Juv = sub(G, u, v); e2 = Juv.number_of_edges(); d2 = sorted(dict(Juv.degree()).values())
cop = [(p, q) for p, q in itertools.combinations(G, 2)
       if (lambda h: h.number_of_edges() == e2 and sorted(dict(h.degree()).values()) == d2 and nx.is_isomorphic(h, Juv))(sub(G, p, q))]
print('pair', u, v, ': copies of its 2-card at', cop, ' |Aut| =', nauts(Juv))
