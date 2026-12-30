#!/usr/bin/env python3
"""Round 85 EXTREMAL, [script].  Checks of the two halves of the "+1 budget" argument.

Test A (hom identity on ring graphs; these graphs are NOT hypomorphs, the test is of the formula):
  G = signed double cover over a base containing the ring R(2,2;e,f) with negative digons, all other
  blocks complete or empty (so M = ring, Q-girth = ell = e+f+4, the Q-odd ell-cycles are the four
  winding cycles), K = G^Q with Q = the two ring edges at b.
  F1 = C_ell with a pendant path of p edges at cycle position 0, F2 = path with q edges,
  X_uv = F1 and F2 glued at u in F1, v in F2.
     D(p,q) := sum_{u,v} [hom(X_uv, K) - hom(X_uv, G)]
  Claim:  D(p,q) = c * eps * sum_{a=0..q} [dA(w_p) dC(w_a w_{q-a}) + dC(w_p) dA(w_a w_{q-a})]
  with the constant c = -4 for every (e,f) (an earlier draft expected -8 at e = f; wrong), where
  dA(g) = g(A_1) - g(A_2), dC(g) = g(C_1) - g(C_2), w_k = walk counts.
Test B (Kocay step, brute force on small graphs): for F1, F2 with |F1|+|F2| = n+1,
     P(Y) := #{(phi1, phi2, u, v): phi_i hom F_i -> Y, phi1(u) = phi2(v)}
  equals  [pairs with proper joint image, weight = #collisions]
        + sum_y s1(y) s2(y) - [injective pairs with proper joint image, weight = |im1 ∩ im2|],
  where s_i(y) = #injective homs of F_i through y.  Every term on the right is a function of
  proper induced subgraphs and of single cards.
"""
import itertools, random, sys
import numpy as np

def ring_graph(e, f, extra, rng, loops=False):
    # base vertices: a, A1, A2, b, E-interior (e-1), c, C1, C2, d, F-interior (f-1), extra others
    # e = 0 identifies c with b, f = 0 identifies d with a (connector of length 0)
    names = ['a', 'A1', 'A2', 'b'] + [f'E{i}' for i in range(e - 1)] + (['c'] if e > 0 else []) + \
            ['C1', 'C2'] + (['d'] if f > 0 else []) + \
            [f'F{i}' for i in range(f - 1)] + [f'x{i}' for i in range(extra)]
    idx = {s: i for i, s in enumerate(names)}
    if e == 0: idx['c'] = idx['b']
    if f == 0: idx['d'] = idx['a']
    N = len(names)
    Epath = ['b'] + [f'E{i}' for i in range(e - 1)] + ['c']
    Fpath = ['d'] + [f'F{i}' for i in range(f - 1)] + ['a']
    M = {}  # matching edges with sign
    def me(x, y, s):
        M[(idx[x], idx[y])] = s; M[(idx[y], idx[x])] = s
    me('a', 'A1', 1); me('a', 'A2', 1); me('A1', 'b', 1); me('A2', 'b', -1)   # digon D1 negative
    me('c', 'C1', 1); me('c', 'C2', 1); me('C1', 'd', 1); me('C2', 'd', -1)   # digon D2 negative
    for P, ln in ((Epath, e), (Fpath, f)):
        if ln == 0: continue
        for x, y in zip(P, P[1:]):
            me(x, y, rng.choice([1, -1]))
    n = 2 * N
    def build(Q):
        A = np.zeros((n, n), dtype=object)
        for x in range(N):
            for y in range(x + 1, N):
                if (x, y) in M:
                    s = M[(x, y)]
                    if (x, y) in Q or (y, x) in Q:
                        s = -s
                    for sh in (0, 1):
                        u = 2 * x + sh; v = 2 * y + (sh if s == 1 else 1 - sh)
                        A[u, v] = A[v, u] = 1
        for (x, y) in comp:
            for su in (0, 1):
                for sv in (0, 1):
                    A[2 * x + su, 2 * y + sv] = A[2 * y + sv, 2 * x + su] = 1
        for x in inner:
            A[2 * x, 2 * x + 1] = A[2 * x + 1, 2 * x] = 1
        return A
    comp = [(x, y) for x in range(N) for y in range(x + 1, N) if (x, y) not in M and rng.random() < 0.5]
    inner = [x for x in range(N) if loops and rng.random() < 0.5]
    Q = {(idx['A1'], idx['b']), (idx['A2'], idx['b'])}
    G = build(set()); K = build(Q)
    return G, K, idx, N

def walks(A, kmax):
    n = A.shape[0]
    w = [np.ones(n, dtype=object)]
    for _ in range(kmax):
        w.append(A.dot(w[-1]))
    return w

def glue_sum(A, ell, p, q):
    n = A.shape[0]
    w = walks(A, max(p, q))
    pw = [np.eye(n, dtype=object)]
    for _ in range(max(ell, p)):
        pw.append(pw[-1].dot(A))
    # H2(y) = sum_a w_a(y) w_{q-a}(y)
    H2 = sum(w[a] * w[q - a] for a in range(q + 1))
    # H1(y) = sum_u #{phi: F1 -> Y, phi(u) = y}
    H1 = np.zeros(n, dtype=object)
    diag = np.array([pw[ell][x, x] for x in range(n)], dtype=object)
    H1 += w[p] * diag                                   # u = cycle position 0
    for j in range(1, ell):                              # other cycle positions
        H1 += (pw[j] * pw[ell - j]).T.dot(w[p])
    for d in range(1, p + 1):                            # pendant vertices
        H1 += pw[d].T.dot(diag) * w[p - d]
    return int((H1 * H2).sum())

CASES = [(1, 1), (1, 2), (2, 1), (2, 2), (1, 3)]

def testA(trials=40, seed=1):
    rng = random.Random(seed)
    bad = 0; nonzero = 0; consts = set()
    for t in range(trials):
        e, f = rng.choice(CASES)
        G, K, idx, N = ring_graph(e, f, rng.randint(0, 4), rng, loops=(t % 2 == 0))
        ell = e + f + 4
        kmax = 5
        wG = walks(G, kmax)
        dA = lambda g: g[2 * idx['A1']] - g[2 * idx['A2']]
        dC = lambda g: g[2 * idx['C1']] - g[2 * idx['C2']]
        for p in range(1, 5):
            for q in range(1, 5):
                D = glue_sum(K, ell, p, q) - glue_sum(G, ell, p, q)
                rhs = sum(dA(wG[p]) * dC(wG[a] * wG[q - a]) + dC(wG[p]) * dA(wG[a] * wG[q - a])
                          for a in range(q + 1))
                c = -4
                # eps = sigma(W_11) = product of signs on a-A1-b-E-c-C1-d-F-a; recover up to sign by ratio
                if rhs == 0:
                    if D != 0: bad += 1
                else:
                    nonzero += 1
                    r = D / rhs
                    consts.add((e == f, abs(r)))
                    if abs(r) != abs(c): bad += 1
    print(f"Test A: trials={trials}, nonzero instances={nonzero}, failures={bad}, |D/rhs| seen={sorted(consts)}")

def homs(F_adj, k, Y):
    n = len(Y)
    out = []
    for phi in itertools.product(range(n), repeat=k):
        if all(Y[phi[a]][phi[b]] for (a, b) in F_adj):
            out.append(phi)
    return out

def testB(seed=2):
    rng = random.Random(seed)
    ok = True
    for (n, F1, k1, F2, k2) in [
        (6, [(0, 1), (1, 2), (2, 0), (0, 3)], 4, [(0, 1), (1, 2)], 3),
        (6, [(0, 1), (1, 2), (2, 3), (3, 0)], 4, [(0, 1), (1, 2)], 3),
        (7, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4)], 5, [(0, 1), (1, 2)], 3),
    ]:
        assert k1 + k2 == n + 1
        for _ in range(3):
            Y = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.random() < 0.55: Y[i][j] = Y[j][i] = 1
            h1 = homs(F1, k1, Y); h2 = homs(F2, k2, Y)
            P = proper = inj_proper = 0
            s1 = [0] * n; s2 = [0] * n
            for a in h1:
                if len(set(a)) == k1:
                    for y in set(a): s1[y] += 1
            for b in h2:
                if len(set(b)) == k2:
                    for y in set(b): s2[y] += 1
            for a in h1:
                sa = set(a)
                for b in h2:
                    sb = set(b)
                    c = sum(1 for x in a for y in b if x == y)
                    P += c
                    if len(sa | sb) < n:
                        proper += c
                        if len(sa) == k1 and len(sb) == k2:
                            inj_proper += len(sa & sb)
            rhs = proper + sum(x * y for x, y in zip(s1, s2)) - inj_proper
            ok &= (P == rhs)
            print(f"Test B: n={n} |F1|={k1} |F2|={k2}: P={P} rhs={rhs} {'ok' if P == rhs else 'FAIL'}")
    print("Test B all ok:", ok)

if __name__ == '__main__':
    testA()
    # connectors of length 0 (not covered by the compiled statement, which assumes e, f > 0)
    for case in [(0, 1), (1, 0), (0, 2), (0, 0)]:
        CASES[:] = [case]
        print('e,f =', case, end=': ')
        testA(trials=12, seed=3)
    testB()
