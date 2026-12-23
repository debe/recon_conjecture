# Referee check of notebook section 5 on the two named graphs only (no enumeration).
# X = Shrikhande - (0,0), Y = 4x4 rook - (0,0). Exact arithmetic (sympy).
import sympy as sp, itertools
from collections import Counter
V16 = [(a, b) for a in range(4) for b in range(4)]
def cayley(S):
    return {(u, w) for u in V16 for w in V16
            if ((w[0]-u[0]) % 4, (w[1]-u[1]) % 4) in S}
shr = cayley({(1,0),(3,0),(0,1),(0,3),(1,1),(3,3)})
rook = cayley({(1,0),(2,0),(3,0),(0,1),(0,2),(0,3)})
v = (0, 0)
def card(E):
    Vs = [u for u in V16 if u != v]
    nbr = [u for u in Vs if (v, u) in E]
    far = [u for u in Vs if (v, u) not in E]
    order = nbr + far            # bijection: neighbours of v first, same order slots
    n = len(order)
    A = sp.zeros(n, n)
    for i, a in enumerate(order):
        for j, b in enumerate(order):
            if (a, b) in E: A[i, j] = 1
    return A, len(nbr)
X, kx = card(shr); Y, ky = card(rook)
n = X.shape[0]; J = sp.ones(n, n); I = sp.eye(n); one = sp.ones(n, 1)
x, y = sp.symbols('x y')
print('n', n, 'nbrs', kx, ky)
cp = lambda M: M.charpoly(x).as_expr()
print('cospectral:', sp.expand(cp(X) - cp(Y)) == 0)
Xc, Yc = J - I - X, J - I - Y
print('complements cospectral:', sp.expand(cp(Xc) - cp(Yc)) == 0)
print('A+yJ spectra equal (y=1,-2, Seidel):', all(sp.expand(cp(X+t*J)-cp(Y+t*J))==0 for t in (1,-2)), sp.expand(cp(J-I-2*X)-cp(J-I-2*Y))==0)
Pk = [I, I]; ok_w = ok_d = True; XW = [];
Xk, Yk = I, I
for k in range(n + 1):
    ok_w &= (Xk*one == Yk*one); ok_d &= all(Xk[i, i] == Yk[i, i] for i in range(n))
    XW.append(Xk*one); Xk, Yk = Xk*X, Yk*Y
print('walk vectors equal under bijection:', ok_w, ' diag of all powers equal:', ok_d)
Wm = sp.Matrix.hstack(*XW); print('walk rank', Wm.rank(), 'corank c =', n - Wm.rank())
def diam(M):
    D = M + M*M
    return all(D[i, j] > 0 for i in range(n) for j in range(n) if i != j)
print('diam<=2: X', diam(X), 'Xc', diam(Xc), 'Y', diam(Y), 'Yc', diam(Yc))
def profile(M):
    deg = [sum(M.row(i)) for i in range(n)]; M2 = M*M
    return Counter((int(M[i, j]), tuple(sorted((deg[i], deg[j]))), int(M2[i, j]))
                   for i, j in itertools.combinations(range(n), 2))
print('pair profile equal (multiset):', profile(X) == profile(Y))
print('pair profile equal under the bijection (entrywise A, A^2):',
      X*X == Y*Y, '(A^2 entrywise)', X == Y, '(A entrywise)')
def k4(M):
    return sum(1 for q in itertools.combinations(range(n), 4)
               if all(M[a, b] for a, b in itertools.combinations(q, 2)))
print('K4 count X', k4(X), 'Y', k4(Y))
# non-main polynomial psi on U = W-perp, and multiplicities
Wb = sp.Matrix.hstack(*Wm.columnspace()); PW = Wb*(Wb.T*Wb).inv()*Wb.T; PU = I - PW
Ub = sp.Matrix.hstack(*PU.columnspace()); AU = (Ub.T*Ub).inv()*Ub.T*X*Ub
print('psi_X =', sp.factor(AU.charpoly(x).as_expr()))
Wy = sp.Matrix.hstack(*[Y**k*one for k in range(n)]); print('W_X == W_Y columns:', Wy == sp.Matrix.hstack(*XW[:n]))
print('charpoly X =', sp.factor(cp(X)))
