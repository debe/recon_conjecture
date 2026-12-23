# Reach of tree polynomials: explicit hand-built graphs only (no enumeration, no sampling).
# S_k = span of tree-polynomial vectors (relative to C) with at most k tree vertices.
# Reports the smallest k with dim S_k = f (number of cells of the coarsest equitable
# partition refining {C, W-C}) and compares with |W|-1 (hypothesis (R)) and |W|/2 ((R2)).
import itertools, networkx as nx
from sympy import Matrix

def equitable_cells(G, C):
    col = {v: (v in C,) for v in G}
    while True:
        new = {v: (col[v], tuple(sorted(col[u] for u in G[v]))) for v in G}
        ids = {c: i for i, c in enumerate(sorted(set(new.values()), key=repr))}
        new = {v: ids[new[v]] for v in G}
        if len(set(new.values())) == len(set(col.values())):
            return len(set(new.values()))
        col = new

def reach(G, C, kmax=None):
    V = sorted(G.nodes, key=repr); n = len(V); idx = {v: i for i, v in enumerate(V)}
    A = Matrix(n, n, lambda i, j: 1 if G.has_edge(V[i], V[j]) else 0)
    one = Matrix([1] * n); oc = Matrix([1 if v in C else 0 for v in V])
    f = equitable_cells(G, C)
    def basis(vs):
        if not vs: return []
        M = Matrix.hstack(*vs); piv = M.rref()[1]
        return [vs[i] for i in piv]
    exact = {1: basis([one, oc])}   # basis of span of polynomials of size <= k
    k = 1
    while True:
        if len(exact[k]) == f: return f, k
        if kmax and k >= kmax: return f, None
        k += 1
        vs = list(exact[k - 1]) + [A * v for v in exact[k - 1]]
        for i in range(2, k):
            j = k + 1 - i
            if j < 2 or j > k - 1 or i > j: continue
            for v in exact[i]:
                for w in exact[j]:
                    vs.append(v.multiply_elementwise(w))
        exact[k] = basis(vs)

def path(m): return nx.path_graph(m)
tests = []
tests.append(('P8, C={0}', path(8), {0}))
tests.append(('P8, C={2}', path(8), {2}))
tests.append(('P9, C={1,5}', path(9), {1, 5}))
tests.append(('co-P7, C={0,3}', nx.complement(path(7)), {0, 3}))
# K4 + z (Example M)
J = nx.Graph(); J.add_edges_from(itertools.combinations([1, 2, 3, 4], 2)); J.add_edges_from([(0, 1), (0, 2)])
tests.append(('Example M, C={1,3}', J, {1, 3}))
# double cone: two P4 with apexes h=8, h'=9 joined
D = nx.Graph(); D.add_edges_from([(0,1),(1,2),(2,3),(4,5),(5,6),(6,7),(8,9)])
D.add_edges_from((8, i) for i in range(4)); D.add_edges_from((9, i) for i in range(4, 8))
tests.append(('double cone on 2 P4, C={0}', D, {0}))
tests.append(('double cone on 2 P4, C={0,5}', D, {0, 5}))
# r35 gadget K (|Aut|=3): t_i t_{i+1}, t_i u_i, u_i v_i, v_i t_{i+1}, u_i l_i ; two copies joined through a hub
def gadget(tag):
    E = []
    for i in range(3):
        t, u, v, l = (tag,'t',i), (tag,'u',i), (tag,'v',i), (tag,'l',i)
        E += [(t, (tag,'t',(i+1)%3)), (t, u), (u, v), (v, (tag,'t',(i+1)%3)), (u, l)]
    return E
H = nx.Graph(); H.add_edges_from(gadget(1)); H.add_edges_from(gadget(2))
H.add_edges_from(((0,'hub',0), (1,'t',i)) for i in range(3)); H.add_edges_from(((0,'hub',0), (2,'u',i)) for i in range(3))
tests.append(('two Z3-gadgets + hub (25 vertices), C={t0,t0}', H, {(1,'t',0), (2,'t',0)}))
for name, G, C in tests:
    n = G.number_of_nodes()
    f, k = reach(G, C, kmax=n + 2)
    print(f'{name}: |W|={n}, cells f={f}, first k with dim S_k=f: {k};  (R) k<=|W|-1: {k is not None and k <= n-1};  (R2) k<=|W|/2: {k is not None and 2*k <= n}')
# automorphism data for the last example (connected graph with two chiral Z3 gadgets)
from networkx.algorithms import isomorphism as iso
auts = list(iso.GraphMatcher(H, H).isomorphisms_iter())
print('two gadgets + hub: |Aut| =', len(auts), ' connected:', nx.is_connected(H), ' complement connected:', nx.is_connected(nx.complement(H)))
sup = [frozenset(v for v in H if m[v] != v) for m in auts]
dis = [(i, j) for i in range(len(auts)) for j in range(i + 1, len(auts)) if sup[i] and sup[j] and not (sup[i] & sup[j])]
print('pairs of nontrivial automorphisms with disjoint supports:', len(dis))
