# r93 cr: growth of the weighted tree-profile algebra on tau-orbits at one rational t (exact rank over Q).
# P_0 = span{1}; P_c = span{ x*f (f in P_{c-1}), f*h (f in P_a, h in P_b, a+b=c), C(x*f) (f in P_{c-1}) },
# C the orbit quotient matrix, x = (t - C)^{-1} 1.  Identity/encoding check only.
from fractions import Fraction as F
import sympy as sp, sys
def growth(C, t, cmax):
    m = len(C)
    M = sp.Matrix(m, m, lambda i, j: (t if i == j else 0) - C[i][j])
    x = list(M.LUsolve(sp.ones(m, 1)))
    Cm = sp.Matrix(C)
    P = [[sp.ones(m, 1)]]
    dims = [1]
    def basis(vs):
        Mx = sp.Matrix.hstack(*vs)
        piv = Mx.rref()[1]
        return [vs[i] for i in piv]
    for c in range(1, cmax + 1):
        vs = list(P[c-1])
        for f in P[c-1]:
            xf = sp.Matrix([x[i]*f[i] for i in range(m)])
            vs.append(xf); vs.append(Cm*xf)
        for a in range(1, c):
            for f in P[a]:
                for h in P[c-a]:
                    vs.append(sp.Matrix([f[i]*h[i] for i in range(m)]))
        B = basis(vs); P.append(B); dims.append(len(B))
        if len(B) == m: break
    return dims
if __name__ == '__main__':
    W16 = [[0,0,0,0,0,0,0,1],[0,0,0,0,0,1,1,0],[0,0,0,0,2,0,0,1],[0,0,0,1,0,2,1,0],
           [0,0,2,0,0,0,2,1],[0,1,0,2,0,0,1,2],[0,1,0,1,2,1,0,2],[1,0,1,0,1,2,2,1]]
    print('W16 dims of P_c, c=0..:', growth(W16, sp.Rational(37, 2), 7))
    for p in (8, 12, 16):
        H = [[1 if i + j >= p - 1 else 0 for j in range(p)] for i in range(p)]   # looped half graph, 0-based
        print('half graph p=%d dims:' % p, growth(H, sp.Rational(3*p + 1, 2), 8))
