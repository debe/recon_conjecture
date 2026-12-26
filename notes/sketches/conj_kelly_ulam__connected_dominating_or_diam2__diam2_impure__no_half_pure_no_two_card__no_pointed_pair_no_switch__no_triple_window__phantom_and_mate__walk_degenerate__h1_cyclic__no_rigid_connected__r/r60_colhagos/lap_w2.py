# Calibration on the explicit pair (W2, twist) of round 57 (n = 19; NOT hypomorphic):
# does the Laplacian characteristic polynomial (and the number of spanning trees) separate it?
# Also the adjacency polynomial and the signless Laplacian, for comparison.
import sys
import sympy as sp
R = "conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__r"
sys.path.insert(0, f"/home/db/repositories/recon_conjecture/notes/sketches/{R}/r57/signedspec")
from profile_lib import build, twist
H = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]
NP = 8
medges = {(r, 4 + c): H[r][c] for r in range(4) for c in range(4)}
Qp = [(1, 5), (1, 6), (2, 5), (2, 6)]
n, adj = build(NP, medges, 0, 3, 0.5, 0.5)
Kl = twist(adj, NP, Qp)
x = sp.symbols('x')
def polys(X):
    A = sp.Matrix(X); D = sp.diag(*[sum(r) for r in X])
    return A.charpoly(x).as_expr(), (D - A).charpoly(x).as_expr(), (D + A).charpoly(x).as_expr()
aG, lG, qG = polys(adj); aK, lK, qK = polys(Kl)
print("n =", n)
print("adjacency polynomial equal:", sp.expand(aG - aK) == 0)
print("Laplacian polynomial equal:", sp.expand(lG - lK) == 0)
print("signless Laplacian polynomial equal:", sp.expand(qG - qK) == 0)
tG = sp.Poly(lG, x).all_coeffs()[-2]; tK = sp.Poly(lK, x).all_coeffs()[-2]
print("n * (number of spanning trees): W2", abs(tG), " twist", abs(tK))
d = sp.Poly(sp.expand(lG - lK), x)
print("Laplacian difference, degree and leading coefficient:", d.degree() if d.as_expr() != 0 else None, d.LC() if d.as_expr() != 0 else None)
