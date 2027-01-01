# r93 cr: exact identity checks for the obstruction to CR(3) (general mu, G-only form of r92/mwk.md section 9).
# Witness W16: 16 vertices, 8 tau-pairs with degrees 1..8 (so every degree class is a tau-orbit), A d = 5 d + 3,
# matching blocks between the pairs 1,5,6 (a triangle of M_tau).  All arithmetic exact (Fractions / sympy).
from fractions import Fraction as F
from itertools import product
import sympy as sp
C = [[0,0,0,0,0,0,0,1],
     [0,0,0,0,0,1,1,0],
     [0,0,0,0,2,0,0,1],
     [0,0,0,1,0,2,1,0],
     [0,0,2,0,0,0,2,1],
     [0,1,0,2,0,0,1,2],
     [0,1,0,1,2,1,0,2],
     [1,0,1,0,1,2,2,1]]
p = 8; n = 16
def lift(C, sign=lambda j, k: 1):
    A = [[0]*n for _ in range(n)]
    for j in range(p):
        if C[j][j]: A[2*j][2*j+1] = A[2*j+1][2*j] = 1
        for k in range(j+1, p):
            if C[j][k] == 2:
                for a in (0, 1):
                    for b in (0, 1): A[2*j+a][2*k+b] = A[2*k+b][2*j+a] = 1
            elif C[j][k] == 1:
                s = 0 if sign(j, k) == 1 else 1
                for a in (0, 1): A[2*j+a][2*k+(a ^ s)] = A[2*k+(a ^ s)][2*j+a] = 1
    return A
A = lift(C)
tau = lambda v: v ^ 1
assert all(A[i][j] == A[j][i] and A[i][i] == 0 for i in range(n) for j in range(n))
assert all(A[tau(i)][tau(j)] == A[i][j] for i in range(n) for j in range(n))          # tau is an automorphism
d = [sum(r) for r in A]
assert all(d[2*j] == d[2*j+1] == j+1 for j in range(p))                               # degree classes = tau-orbits
assert all(sum(A[i][j]*d[j] for j in range(n)) == 5*d[i] + 3 for i in range(n))       # A d = 5 d + 3: two main eigenvalues
assert C[1][5] == C[1][6] == C[5][6] == 1                                             # triangle of matching blocks
# walk vector x(t) = (t - 5 + d)/(t^2 - 5 t - 3): check (tI - A) x = 1 identically in t
t = sp.symbols('t')
x = [sp.Rational(1)*(t - 5 + d[i])/(t**2 - 5*t - 3) for i in range(n)]
assert all(sp.simplify(t*x[i] - sum(A[i][j]*x[j] for j in range(n)) - 1) == 0 for i in range(n))
g = [x[2*j] for j in range(p)]                                                        # walk value of pair j
# w_j = 1 / prod_{i != j} (d_j - d_i) on the pairs; mu = w (x) w (x) w
dd = [j+1 for j in range(p)]
w = []
for j in range(p):
    q = F(1)
    for i in range(p):
        if i != j: q *= (dd[j] - dd[i])
    w.append(1/q)
assert all(v != 0 for v in w)
# one-position moments: sum_j w_j g_j(t)^e == 0 identically in t for 1 <= e <= 6 (= p - 2); nonzero at e = 7
mom = [sp.simplify(sum(sp.Rational(w[j].numerator, w[j].denominator)*g[j]**e for j in range(p))) for e in range(0, 8)]
assert all(mom[e] == 0 for e in range(0, 7)) and mom[7] != 0
# CR(3) hypothesis: every e with e_m >= 1 and e1+e2+e3 <= n-1 = 15 has some e_m <= 5 <= 6, and the sum factorises
bad = [e for e in product(range(1, n), repeat=3) if sum(e) <= n-1 and min(e) > 6]
assert bad == []
print('W16: tau automorphism, degree classes = orbits, A d = 5 d + 3, x(t) affine in d: OK')
print('w =', w)
print('sum_j w_j g_j^e = 0 for e = 0..6, all t; mu = w(x)w(x)w is orthogonal to every budgeted monomial; mu(1,5,6) =', w[1]*w[5]*w[6])
# same with L = 4 on the 8-vertex graph of the text (pairs of degrees 2,3,4,5, matching 4-cycle 0-2-1-3)

# ---- W20: the same obstruction with diam(G) <= 2 and diam(complement) <= 2 (n = 20, pairs of degrees 4..13, A d = 7 d + 21)
C20 = [[0,0,0,0,0,0,0,1,1,2],[0,0,0,0,1,0,1,0,1,2],[0,0,0,0,1,0,2,1,2,0],[0,0,0,1,0,2,1,2,0,1],[0,1,1,0,0,2,0,1,2,1],
       [0,0,0,2,2,0,2,2,1,0],[0,1,2,1,0,2,0,1,1,2],[1,0,1,2,1,2,1,0,1,2],[1,1,2,0,2,1,1,1,1,2],[2,2,0,1,1,0,2,2,2,1]]
crossed = {(0,7),(0,8),(1,4),(3,6),(4,7),(4,9),(5,8)}
p = 10; n = 20
A = lift(C20, sign=lambda j, k: -1 if (j, k) in crossed else 1)
assert all(A[i][j] == A[j][i] and A[i][i] == 0 for i in range(n) for j in range(n))
assert all(A[tau(i)][tau(j)] == A[i][j] for i in range(n) for j in range(n))
d = [sum(r) for r in A]
assert all(d[2*j] == d[2*j+1] == j+4 for j in range(p))
assert all(sum(A[i][j]*d[j] for j in range(n)) == 7*d[i] + 21 for i in range(n))
assert C20[2][4] == C20[2][7] == C20[4][7] == 1
def diam_le2(A):
    m = len(A)
    return all(A[i][j] or any(A[i][k] and A[k][j] for k in range(m)) for i in range(m) for j in range(m) if i != j)
Ac = [[0 if i == j else 1 - A[i][j] for j in range(n)] for i in range(n)]
assert diam_le2(A) and diam_le2(Ac)
x = [(t - 7 + d[i])/(t**2 - 7*t - 21) for i in range(n)]
assert all(sp.simplify(t*x[i] - sum(A[i][j]*x[j] for j in range(n)) - 1) == 0 for i in range(n))
assert [e for e in product(range(1, n), repeat=3) if sum(e) <= n-1 and min(e) > p-2] == []
print('W20: tau automorphism, degree classes = orbits, A d = 7 d + 21, both diameters <= 2, matching triangle (2,4,7): OK')
print('     budget n-1 = 19 forces an exponent <= 6 <= p-2 = 8, so the divided-difference weights give mu = w(x)w(x)w')
