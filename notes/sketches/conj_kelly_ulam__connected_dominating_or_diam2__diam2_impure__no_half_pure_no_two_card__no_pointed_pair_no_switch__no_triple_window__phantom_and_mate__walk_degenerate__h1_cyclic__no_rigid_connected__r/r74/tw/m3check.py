#!/usr/bin/env python3
"""Round 74 (line TW): numeric cross-check of the compiled statement `twoCardSchur` on the explicit
graph K10 (klein.py seed 10): the pairs (12, 14) and (13, 15) have isomorphic 2-cards and lie in
four different orbits of the H1 involution.  Exact integer arithmetic, coefficients 0..K of
  Dm = R_xx R_yy - R_xy^2,   Nm = R_yy a_x^2 - 2 R_xy a_x a_y + R_xx a_y^2,
with R = sum_k A^k X^k and a_x = sum_b R_xb.  Also prints the dominating-edge check for half(6).
Evidence only.  Usage (repository root): PYTHONPATH=tools/search python3 m3check.py
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import klein, chain

K = 14


def series(n, E):
    A = [[0] * n for _ in range(n)]
    for a, b in E:
        A[a][b] = A[b][a] = 1
    P = [[int(i == j) for j in range(n)] for i in range(n)]
    out = []
    for _ in range(K + 1):
        out.append(P)
        P = [[sum(P[i][t] * A[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
    r = lambda a, b: [out[k][a][b] for k in range(K + 1)]
    w = lambda a: [sum(out[k][a]) for k in range(K + 1)]
    return r, w


def mul(f, g):
    return [sum(f[i] * g[k - i] for i in range(k + 1)) for k in range(K + 1)]


def lin(*terms):
    return [sum(c * f[k] for c, f in terms) for k in range(K + 1)]


def DN(r, w, x, y):
    D = lin((1, mul(r(x, x), r(y, y))), (-1, mul(r(x, y), r(x, y))))
    N = lin((1, mul(r(y, y), mul(w(x), w(x)))), (-2, mul(r(x, y), mul(w(x), w(y)))),
            (1, mul(r(x, x), mul(w(y), w(y)))))
    return D, N


if __name__ == '__main__':
    n, E, tau, pi, (x, y, p, q) = klein.build(3, 10)
    r, w = series(n, E)
    D1, N1 = DN(r, w, x, y)
    D2, N2 = DN(r, w, p, q)
    print('K10: pairs', (x, y), (p, q), ' Dm equal:', D1 == D2, ' Nm equal:', N1 == N2,
          ' (coefficients 0..%d)' % K)
    print('   walk series differ: a_x != a_p:', w(x) != w(p), ' a_y != a_q:', w(y) != w(q),
          ' a_x != a_q:', w(x) != w(q), ' a_y != a_p:', w(y) != w(p))
    D3, N3 = DN(r, w, x, p)
    print('   contrast pair', (x, p), ': Dm equal to (x, y):', D3 == D1, ' Nm equal:', N3 == N1)
    print('   Dm(x,y) =', D1[:7], ' Nm(x,y) =', N1[:5])
    m = 6
    G = chain.half(m)
    dom = [(a, b) for a in range(2 * m) for b in G.adj[a] if a < b
           and all(z in G.adj[a] or z in G.adj[b] for z in range(2 * m) if z not in (a, b))]
    print('half(6): dominating edges:', dom)
