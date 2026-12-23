# Control for notebook.md Claim 14 / Theorem 15 on the two hand-built towers (no enumeration):
# r_A = r_C, the Schur factorisation, and the multiplicities of the eigenvalues of J in the support of 1_A.
import networkx as nx, numpy as np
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
    return G, c(L), c(1)
for kind in ('pendant', 'diam2'):
    G, x, y = tower(kind)
    J = G.copy(); J.remove_nodes_from([x, y]); nodes = sorted(J)
    A = nx.to_numpy_array(J, nodelist=nodes)
    ia = np.array([float(v in G[x]) for v in nodes]); ic = np.array([float(v in G[y]) for v in nodes])
    ev, U = np.linalg.eigh(A)
    groups = []                      # cluster equal eigenvalues
    for i, e in enumerate(ev):
        if groups and abs(e - ev[groups[-1][-1]]) < 1e-8: groups[-1].append(i)
        else: groups.append([i])
    wA = [float(np.sum((U[:, g].T @ ia) ** 2)) for g in groups]; wC = [float(np.sum((U[:, g].T @ ic) ** 2)) for g in groups]
    supp = [g for g, w in zip(groups, wA) if w > 1e-10]
    print(kind, ': n-2 =', len(nodes), ' distinct eigenvalues of J:', len(groups), ' max |w_mu(A) - w_mu(C)| =',
          max(abs(p - q) for p, q in zip(wA, wC)), ' eigenvalues in supp(1_A):', len(supp),
          ' of multiplicity > 1:', sum(1 for g in supp if len(g) > 1),
          ' min gap in supp:', min(abs(ev[supp[i + 1][0]] - ev[supp[i][-1]]) for i in range(len(supp) - 1)))

# Claim 5(e): phi(G-u) phi(G-w) - phi(G) phi(G-u-w) is a perfect square (Desnanot-Jacobi), and the
# square-compatibility of card types.  Pendant control, L = 4; exact arithmetic with sympy.
import sympy as sp
lam = sp.symbols('lam')
def cp(g):
    return sp.Poly(sp.Matrix(nx.to_numpy_array(g, nodelist=sorted(g), dtype=int)).charpoly(lam).as_expr(), lam)
def is_square(P):
    if P.is_zero: return True
    c, fs = sp.factor_list(P.as_expr(), lam)
    return all(e % 2 == 0 for _, e in fs) and sp.sqrt(c).is_rational
def sub(g, *vs):
    h = g.copy(); h.remove_nodes_from(vs); return h
G, x, y = tower('pendant'); c = lambda j: ('c', j)
pG = cp(G); J = sub(G, x, y); pJ = cp(J); pF = cp(sub(G, x))
for u, w in [(x, y), (x, c(3)), (c(1), c(2)), (('t', 0), ('u', 3))]:
    print('pair', u, w, ' Desnanot-Jacobi difference is a square:',
          is_square(cp(sub(G, u)) * cp(sub(G, w)) - pG * cp(sub(G, u, w))))
# which card types T (cards containing J: at c_1..c_4) are square-compatible with F over J?
for v in [c(1), c(2), c(3), c(4)]:
    print('card at', v, ': phi(F) phi(T) - phi(G) phi(J) is a square:', is_square(pF * cp(sub(G, v)) - pG * pJ))
