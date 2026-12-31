"""psi squarefree with two factors: K = A P_W + sum D_i A P_i D_i (r43 S1). For each hole x with P_i e_x != 0 for all i test
T_x := P_W + sum s_i(x) D_i P_i : orthogonal, T_x e_x = e_x, T_x A T_x^T = A_K; and for every card map P: C = P^-1 T_x is a symmetric
involution. Also counts whether one T serves all such x, whether T_x is symmetric, whether the D_i can be chosen equal. n = 6."""
import itertools, networkx as nx
from networkx.generators.atlas import graph_atlas_g
from core import *
def S(M): return sp.Matrix(len(M), len(M), lambda i, j: sp.Rational(M[i][j].numerator, M[i][j].denominator) if M[i][j] else 0)
tot = bad = maps = badC = nonsym = pairs = differ = 0; ex = None
print('D@c, x=0, lam=0: ', end='')
G = nx.from_graph6_bytes(b'D@c'); A5 = sp.Matrix(5, 5, lambda i, j: int(G.has_edge(i, j))); R = (X*sp.eye(5)-A5).inv()
for x in range(5): print('x', x, 'R_xx(0)', sp.limit(sp.factor(R[x, x]), X, 0), '(R1)_x(0)', sp.limit(sp.factor(sum(R[x, :])), X, 0), end=' | ')
print()
for G in graph_atlas_g():
    n = G.number_of_nodes()
    if n != 6 or not nx.is_connected(G): continue
    A = [set(G[v]) for v in range(n)]; free, bas = null(walks(A, n), n)
    if len(bas) < 2: continue
    T0 = restrict(mat(A, n), free, bas); p = charp(T0); fl = p.factor_list()[1]
    if len(fl) != 2 or any(m > 1 for _, m in fl): continue
    PU = S(proj(bas, n)); M = S([[F(a) for a in r] for r in mat(A, n)]); PW = sp.eye(n)-PU; Pi = []
    for i in (0, 1):
        f, g = fl[i][0], fl[1-i][0]; s, t, h = sp.gcdex(f, g)   # t*g = 1 mod f
        e = sp.rem(t*g, p); E = sp.zeros(n); 
        for c in e.all_coeffs(): E = E*M+c*sp.eye(n)
        Pi.append(E*PU)
    sig = [d for d in itertools.product([1, -1], repeat=n) if d[0] == 1]; done = {}
    cand = []
    for q in Pi:
        l = {}
        for d in sig: D = sp.diag(*d); l.setdefault(tuple(D*M*q*D), D)
        cand.append(l)
    for (k1, D1) in cand[0].items():
        for (k2, D2) in cand[1].items():
            K = M*PW+sp.Matrix(n, n, list(k1))+sp.Matrix(n, n, list(k2))
            if K == M or not all(a in (0, 1) for a in K) or any(K[i, i] for i in range(n)): continue
            if D1*Pi[0]*D1+D2*Pi[1]*D2 != PU: continue
            pairs += 1; differ += tuple(D1*M*Pi[0]*D1+D1*M*Pi[1]*D1) != tuple(PU*K) and tuple(D2*M*Pi[0]*D2+D2*M*Pi[1]*D2) != tuple(PU*K)
            H = nx.Graph([(i, j) for i in range(n) for j in range(i) if K[i, j]]); H.add_nodes_from(range(n)); Ts = set()
            for x in range(n):
                if Pi[0][x, x] == 0 or Pi[1][x, x] == 0: continue
                T = PW+D1[x, x]*D1*Pi[0]+D2[x, x]*D2*Pi[1]; tot += 1; Ts.add(tuple(T)); nonsym += T != T.T
                ex_ = sp.eye(n)[:, x]; bad += not (T*T.T == sp.eye(n) and T*ex_ == ex_ and T*M*T.T == K)
                g1 = G.subgraph([v for v in range(n) if v != x]).copy(); h1 = H.subgraph([v for v in range(n) if v != x]).copy()
                for f in nx.isomorphism.GraphMatcher(g1, h1).isomorphisms_iter():
                    P = sp.zeros(n); P[x, x] = 1
                    for a, b in f.items(): P[b, a] = 1
                    C = P.T*T; maps += 1; badC += not (C == C.T and C*C == sp.eye(n))
print('aligned pairs', pairs, 'no common D', differ, 'holes', tot, 'T_x fails', bad, 'T_x not symmetric', nonsym, 'card maps', maps, 'C not involution', badC)
