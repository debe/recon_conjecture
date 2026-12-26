# Script check, on the explicit graph W2 and its twist, of the lift identity behind the r-point ties:
#   sum over u in [x_1], ..., (one vertex of each tau-pair)  prod_i (A^{a_i})(u_i, u_{i+1})
#     =  prod_i P_{a_i}(x_i, x_{i+1}) + prod_i (B^{a_i})(x_i, x_{i+1}),
# P_k(x,y) = A^k(x+,y+) + A^k(x+,y-) (the same for G and every twist), B = signed matrix on representatives.
import sys, itertools, random
import numpy as np
R = "conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__r"
sys.path.insert(0, f"/home/db/repositories/recon_conjecture/notes/sketches/{R}/r57/signedspec")
from profile_lib import build, twist, Bmat
H = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]
NP = 8
medges = {(r, 4 + c): H[r][c] for r in range(4) for c in range(4)}
Qp = [(1, 5), (1, 6), (2, 5), (2, 6)]
n, adj = build(NP, medges, 0, 3, 0.5, 0.5)
Kl = twist(adj, NP, Qp)
rng = random.Random(1); checks = 0; psame = True
for X in (adj, Kl):
    A = np.array(X, dtype=object); B = np.array(Bmat(X, NP), dtype=object)
    pw = [np.linalg.matrix_power(A, k) for k in range(6)]; bw = [np.linalg.matrix_power(B, k) for k in range(6)]
    for _ in range(300):
        r = rng.choice([2, 3, 4]); xs = [rng.randrange(NP) for _ in range(r)]; as_ = [rng.randrange(1, 5) for _ in range(r)]
        lhs = 0
        for eps in itertools.product((0, 1), repeat=r):
            t = 1
            for i in range(r):
                t *= pw[as_[i]][2 * xs[i] + eps[i]][2 * xs[(i + 1) % r] + eps[(i + 1) % r]]
            lhs += t
        P = 1; Bp = 1
        for i in range(r):
            a, x, y = as_[i], xs[i], xs[(i + 1) % r]
            P *= pw[a][2 * x][2 * y] + pw[a][2 * x][2 * y + 1]
            Bp *= bw[a][x][y]
            assert bw[a][x][y] == pw[a][2 * x][2 * y] - pw[a][2 * x][2 * y + 1]
        assert lhs == P + Bp; checks += 1
AG = np.array(adj, dtype=object); AK = np.array(Kl, dtype=object)
for k in range(1, 6):
    PG = np.linalg.matrix_power(AG, k); PK = np.linalg.matrix_power(AK, k)
    for x in range(NP):
        for y in range(NP):
            if PG[2*x][2*y] + PG[2*x][2*y+1] != PK[2*x][2*y] + PK[2*x][2*y+1]: psame = False
print("lift identity verified in", checks, "instances (r = 2, 3, 4; a_i <= 4) on W2 and its twist")
print("symmetric parts P_k equal for W2 and its twist (k <= 5):", psame)
BG = np.array(Bmat(adj, NP), dtype=object); BK = np.array(Bmat(Kl, NP), dtype=object)
z = [1, 5, 0, 4]
print("4-point product on the matching 4-cycle 1-5-0-4: W2", int(np.prod([BG[z[i]][z[(i+1)%4]] for i in range(4)])),
      " twist", int(np.prod([BK[z[i]][z[(i+1)%4]] for i in range(4)])), " (pattern C_4 with 4 roots; in range iff 4 s' <= n - 1 = 18; s'(W2) = 4)")
print("hub entries (B^a)(1,0), a <= 5 (all zero: the 3-point hub argument does not apply to W2):", [int(np.linalg.matrix_power(BG, a)[1][0]) for a in range(1, 6)])
