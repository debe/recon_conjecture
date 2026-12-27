#!/usr/bin/env python3
"""Matrix-level check of the weighted-hub mechanism on the toral blocks T_{2k} (exact integers).

One signed graph per k (McKee-Smyth T_{2k}: layers L_i = {v_i, w_i}, i in Z/k, complete bipartite
between consecutive layers, layer block M = u v^T with u = (1,1), v = (1,-1), so M_i M_{i+1} = 0
and B^2 = 4 I).  This is NOT a graph witness for the leaf: it only checks that the hypotheses of
the compiled `whub_cut` are satisfiable on a toral block, and what the blind range is.

Checks, for each k:
 (a) B^2 = 4 I; zero diagonal; triangle-free (k >= 4);
 (b) Q = the 4 edges between layers 0 and 1 is even on every 4-cycle, odd on the winding cycle,
     (B^Q)^2 = 4 I, and every cyclic product with <= 2 pins of powers agrees (exponents <= 6);
 (c) the 4-cycles together with ONE winding cycle span the cycle space over F_2;
 (d) weighted hub: weights g (random positive integers), hub h = v_0, word for a vertex of layer
     +-t: t-1 letters g; for w_0: one letter g; for v_0: one letter g.  All entries
     E_j = cw(B)(word_j)[h, j] are nonzero when g separates every twin pair and the layer sums
     of layers 1 and -1 differ; E_j = +-prod (g(v_s) - g(w_s)) for 1 <= t < k/2;
 (e) with unit weights (g = 1) the entries E_j vanish for every vertex at distance >= 2 (blind);
 (f) the weighted two-pin tie at the antipodal edge detects Q: the cyclic product
     E^X_j X[j,k] E^X_k differs from E_j B[j,k] E_k.
"""
import itertools, random, sys

def t2k(k):
    n = 2 * k
    B = [[0] * n for _ in range(n)]
    V = lambda i: 2 * (i % k)
    Wd = lambda i: 2 * (i % k) + 1
    for i in range(k):
        # M[row in layer i][col in layer i+1] = u_row * v_col, u=(1,1), v=(1,-1)
        for r, a in enumerate((V(i), Wd(i))):
            for c, b in enumerate((V(i + 1), Wd(i + 1))):
                s = 1 if c == 0 else -1
                B[a][b] += s
                B[b][a] += s
    return n, B

def mul(A, B):
    n = len(A)
    return [[sum(A[i][l] * B[l][j] for l in range(n) if A[i][l]) for j in range(n)] for i in range(n)]

def cw(B, word):
    # B * D_x1 * B * ... * D_xm * B
    M = B
    for x in word:
        n = len(B)
        MD = [[M[i][j] * x[j] for j in range(n)] for i in range(n)]
        M = mul(MD, B)
    return M

def rank2(rows):
    basis = []
    for x in rows:
        for b in basis:
            if x ^ b < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)

def main():
    random.seed(67)
    for k in range(5, 12):
        n, B = t2k(k)
        I4 = [[4 if i == j else 0 for j in range(n)] for i in range(n)]
        assert mul(B, B) == I4, k
        assert all(B[i][i] == 0 for i in range(n))
        assert all(B[i][j] * B[j][l] * B[l][i] == 0 for i in range(n) for j in range(n) for l in range(n))
        layer = lambda x: x // 2
        Qset = {(a, b) for a in range(n) for b in range(n) if B[a][b] and {layer(a), layer(b)} == {0, 1}}
        q = lambda a, b: -1 if (a, b) in Qset else 1
        X = [[q(a, b) * B[a][b] for b in range(n)] for a in range(n)]
        assert mul(X, X) == I4
        # 4-cycles
        adj = {a: [b for b in range(n) if B[a][b]] for a in range(n)}
        E = sorted({(min(a, b), max(a, b)) for a in range(n) for b in adj[a]})
        eid = {e: i for i, e in enumerate(E)}
        ev = lambda a, b: 1 << eid[(min(a, b), max(a, b))]
        four = []
        for a in range(n):
            for b, c in itertools.combinations(adj[a], 2):
                for d in adj[b]:
                    if d != a and d in adj[c]:
                        assert q(a, b) * q(b, d) * q(d, c) * q(c, a) == 1
                        four.append(ev(a, b) ^ ev(b, d) ^ ev(d, c) ^ ev(c, a))
        wind = 0
        sgn = 1
        for i in range(k):
            a, b = 2 * i, 2 * ((i + 1) % k)
            wind ^= ev(a, b)
            sgn *= q(a, b)
        assert sgn == -1
        dim = len(E) - n + 1
        r4 = rank2(four)
        r5 = rank2(four + [wind])
        # (b) <= 2-pin blindness on powers
        PB = [B]; PX = [X]
        for _ in range(5):
            PB.append(mul(PB[-1], B)); PX.append(mul(PX[-1], X))
        ok2 = all(PX[a][i][j] * PX[b][j][l] * PX[c][l][i] == PB[a][i][j] * PB[b][j][l] * PB[c][l][i]
                  for a in range(4) for b in range(4) for c in range(4)
                  for i in range(1) for j in range(n) for l in range(n))
        # (d) weighted hub
        g = [random.randint(1, 9) for _ in range(n)]
        for i in range(k):
            while g[2 * i] == g[2 * i + 1]:
                g[2 * i + 1] = random.randint(1, 9)
        while g[2] + g[3] == g[2 * (k - 1)] + g[2 * (k - 1) + 1]:
            g[2] += 1
        one = [1] * n
        h = 0
        def word_len(j):
            L = layer(j)
            t = min(L, k - L)
            if L == 0:
                return 1
            return t - 1
        EB = {}; EX = {}; E1 = {}
        cache = {}
        for j in range(n):
            m = word_len(j)
            if m not in cache:
                cache[m] = (cw(B, [g] * m), cw(X, [g] * m), cw(B, [one] * m))
            EB[j] = cache[m][0][h][j]; EX[j] = cache[m][1][h][j]; E1[j] = cache[m][2][h][j]
        nonzero = all(EB[j] != 0 for j in range(n))
        prodform = True
        for j in range(n):
            L = layer(j); t = min(L, k - L)
            if 1 <= t and 2 * t < k:
                rng = range(1, t) if L == t else range(k - t + 1, k)
                p = 1
                for s in rng:
                    p *= g[2 * s] - g[2 * s + 1]
                prodform &= abs(EB[j]) == abs(p)
        blind = all(E1[j] == 0 for j in range(n) if layer(j) not in (1, k - 1) and j != h)
        signs_ok = all(abs(EX[j]) == abs(EB[j]) for j in range(n))
        # (f) antipodal edge: layers t0 = k//2 and t0+1
        t0 = (k - 1) // 2
        j, l = 2 * t0, 2 * (t0 + 1)
        assert B[j][l] != 0
        lhs = EX[j] * X[j][l] * EX[l]; rhs = EB[j] * B[j][l] * EB[l]
        cost_letters = word_len(j) + word_len(l)
        print(f"k={k} pairs={n} cycle_dim={dim} four_span={r4} with_winding={r5} "
              f"blind2pins={ok2} hub_nonzero={nonzero} product_formula={prodform} "
              f"unit_weights_blind={blind} |E^X|=|E|:{signs_ok} "
              f"antipodal_tie_detects_Q={lhs != rhs} (lhs={lhs}, rhs={rhs}) "
              f"weighted_letters_on_antipodal_triangle={cost_letters}")

if __name__ == "__main__":
    main()
