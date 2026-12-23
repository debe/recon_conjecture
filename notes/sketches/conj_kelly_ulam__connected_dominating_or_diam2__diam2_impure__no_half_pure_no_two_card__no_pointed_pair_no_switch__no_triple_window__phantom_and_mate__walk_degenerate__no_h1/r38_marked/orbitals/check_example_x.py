# Test of O3(a) and O8 on Example X of the sibling line r38_marked/residual:
# one hand-built graph J = C_5[P_4] (20 vertices) with the set C given there. No enumeration.
import networkx as nx
from networkx.algorithms import isomorphism as iso
from sympy import Matrix
K, P = 5, 4
W = [(i, p) for i in range(K) for p in range(P)]
J = nx.Graph(); J.add_nodes_from(W)
for u in W:
    for v in W:
        if u < v:
            (i, p), (j, q) = u, v
            if (i == j and abs(p - q) == 1) or (i != j and (i - j) % K in (1, K - 1)):
                J.add_edge(u, v)
import sys
C = frozenset(eval(sys.argv[1])) if len(sys.argv) > 1 else frozenset({(0,0), (0,1), (1,1), (1,2), (2,0), (3,1)})
Gamma = list(iso.GraphMatcher(J, J).isomorphisms_iter())
img = lambda m, X: frozenset(m[v] for v in X)
S = [m for m in Gamma if img(m, C) == C]
Omega = sorted({img(m, C) for m in Gamma}, key=sorted)
print('|Gamma| =', len(Gamma), ' |S| =', len(S), ' |Omega| =', len(Omega), ' k0 =', (len(W) - 1) // 2)
# S normal?
compose = lambda m1, m2: {v: m1[m2[v]] for v in W}
inv = lambda m: {m[v]: v for v in W}
key = lambda m: tuple(m[v] for v in W)
Skeys = {key(m) for m in S}
print('S normal in Gamma:', all(key(compose(compose(g, s), inv(g))) in Skeys for g in Gamma for s in S))
# S-orbits on W and coarsest equitable partition refining {C, W-C}
Sorb = sorted({frozenset(m[w] for m in S) for w in W}, key=sorted)
col = {v: (v in C,) for v in W}
while True:
    new = {v: (col[v], tuple(sorted(col[u] for u in J[v]))) for v in W}
    ids = {c: i for i, c in enumerate(sorted(set(new.values()), key=repr))}
    new = {v: ids[new[v]] for v in W}
    if len(set(new.values())) == len(set(col.values())): break
    col = new
cells = sorted({frozenset(v for v in W if col[v] == c) for c in set(col.values())}, key=sorted)
print('S-orbits on W:', len(Sorb), ' equitable cells:', len(cells), ' cells = S-orbits:', set(cells) == set(Sorb))
# reach of tree polynomials
n = len(W); A = Matrix(n, n, lambda i, j: 1 if J.has_edge(W[i], W[j]) else 0)
one = Matrix([1] * n); oc = Matrix([1 if v in C else 0 for v in W])
def basis(vs):
    M = Matrix.hstack(*vs); return [vs[i] for i in M.rref()[1]]
B = {1: basis([one, oc])}; k = 1
while len(B[k]) < len(cells) and k < n:
    k += 1
    vs = list(B[k - 1]) + [A * v for v in B[k - 1]]
    for i in range(2, k):
        j = k + 1 - i
        if 2 <= j <= k - 1 and i <= j:
            vs += [v.multiply_elementwise(w) for v in B[i] for w in B[j]]
    B[k] = basis(vs)
print('first k with dim F_k(C) = number of cells:', k, ' dims:', [len(B[i]) for i in sorted(B)])
# do cell profiles separate the S-orbits on Omega?
prof = lambda X: tuple(len(X & c) for c in cells)
sub = {}
for X in Omega:
    sub.setdefault(prof(X), set()).add(frozenset(img(s, X) for s in S))
print('number of S-orbits on Omega:', len({frozenset(img(s, X) for s in S) for X in Omega}),
      ' distinct cell profiles:', len(sub), ' profiles separate suborbits:', all(len(v) == 1 for v in sub.values()))
# O3(a): coloured card-rigidity of (J; C) and plain card-rigidity of J
def rigid(Cset, z):
    for v in W:
        if (z in Cset) != (v in Cset) or J.degree(z) != J.degree(v): continue
        H1 = J.subgraph([t for t in W if t != z]).copy(); H2 = J.subgraph([t for t in W if t != v]).copy()
        nx.set_node_attributes(H1, {t: t in Cset for t in H1}, 'c'); nx.set_node_attributes(H2, {t: t in Cset for t in H2}, 'c')
        gm = iso.GraphMatcher(H1, H2, node_match=lambda x, y: x['c'] == y['c'])
        for m in gm.isomorphisms_iter():
            if {m[t] for t in J[z]} != set(J[v]): return False
    return True
print('(J;C) card-rigid at:', [z for z in W if rigid(C, z)])
print('J card-rigid at    :', [z for z in W if rigid(frozenset(), z)])
