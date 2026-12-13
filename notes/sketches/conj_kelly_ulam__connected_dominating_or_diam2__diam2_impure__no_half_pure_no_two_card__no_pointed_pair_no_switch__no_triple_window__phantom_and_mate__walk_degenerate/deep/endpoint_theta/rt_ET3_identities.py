"""Red-team random check of the pure graph identities (1)-(5) and the C4 test of ET1/ET2/ET3.

NO hypomorphism is assumed: these are identities for hom(H, G^Q) - hom(H, G) for an
arbitrary graph G with an involution tau whose matching graph M contains a K_{2,4} ring
(hubs a, b; A1, A2, C1, C2) with the sign pattern (P), Q = {bA1, bA2} (after a random
switching), random complete/empty blocks, random inner bits, random fixed vertices, and
extra M-structure attached to the ring by at most one M-edge per extra component (so the
Q-odd 4-cycles are exactly the Z_st and there is no Q-odd 5-cycle).

Option --twin4 adds extra orbits X ~ A1, A2 and Y ~ C1, C2 in M (Q-even 4-cycles touching
the ring; hypotheses of ET1/ET2 still hold).

Option --odd5 adds an M-path a - X - Y - C1 ... that creates Q-odd 5-cycles, to confirm
the ET2 formula then fails (sanity check that the test has teeth).

A pass is evidence about the identities only; it confirms nothing about ET3.
"""
import random
import sys


def mm(X, Y):
    n = len(X)
    Yt = list(zip(*Y))
    return [[sum(a * b for a, b in zip(X[i], Yt[j])) for j in range(n)] for i in range(n)]


def build(rng, n_extra_pairs, n_fixed, odd5=False, twin4=False):
    P = 6 + n_extra_pairs
    a, b, A1, A2, C1, C2 = range(6)
    # block[i][j] for i<j pair orbits: 0 none, 1 complete, ('m', s) matching sign s
    block = {}
    msign = {}
    for i in range(6):
        for j in range(i + 1, 6):
            block[(i, j)] = rng.choice([0, 1])  # non-M blocks among ring orbits (not M edges)
    ring = {(a, A1): 1, (a, A2): 1, (a, C1): 1, (a, C2): 1,
            (b, A1): 1, (b, A2): -1, (b, C1): 1, (b, C2): -1}
    eps = rng.choice([1, -1])
    if eps == -1:
        ring[(a, C1)] = -1
        ring[(a, C2)] = -1
    for e, s in ring.items():
        msign[e] = s
    Q = {(b, A1), (b, A2)}
    # extra M edges among extra orbits (random graph), components attached by <= 1 edge
    extras = list(range(6, P))
    for i in extras:
        for j in extras:
            if i < j and rng.random() < 0.35:
                msign[(i, j)] = rng.choice([1, -1])
    # components of extra M graph
    comp = {i: i for i in extras}

    def find(x):
        while comp[x] != x:
            x = comp[x]
        return x
    for (i, j) in list(msign):
        if i >= 6 and j >= 6:
            comp[find(i)] = find(j)
    roots = {find(i) for i in extras}
    for rt in roots:
        if rng.random() < 0.8:
            members = [i for i in extras if find(i) == rt]
            i = rng.choice(members)
            j = rng.choice(range(6))
            msign[(j, i)] = rng.choice([1, -1])
    if odd5 and len(extras) >= 2:
        X, Y = extras[0], extras[1]
        msign = {k: v for k, v in msign.items() if not (X in k or Y in k)}
        msign[(a, X)] = 1
        msign[(X, Y)] = 1
        msign[(C1, Y)] = 1  # a-X-Y-C1-b-A1-a is a 6-cycle; a-X-Y-C1-a is a 4-cycle (Q-even)
        # make a Q-odd 5-cycle: b-A1? use A1 - X edge: A1-X-Y-C1-b-A1 (5-cycle with bA1 in Q)
        del msign[(a, X)]
        msign[(A1, X)] = 1
    if twin4 and len(extras) >= 1:
        # extra orbit X joined in M to A1 and A2 (and Y to C1, C2): adds Q-even 4-cycles
        # A_1 X A_2 h through the ring, keeps the Q-odd 4-cycles = Z_st, no Q-odd 5-cycle
        X = extras[0]
        msign = {k: v for k, v in msign.items() if X not in k}
        msign[(A1, X)] = rng.choice([1, -1]); msign[(A2, X)] = rng.choice([1, -1])
        if len(extras) >= 2:
            Y = extras[1]
            msign = {k: v for k, v in msign.items() if Y not in k}
            msign[(C1, Y)] = rng.choice([1, -1]); msign[(C2, Y)] = rng.choice([1, -1])
    for i in range(P):
        for j in range(i + 1, P):
            if (i, j) not in msign and (i, j) not in block:
                block[(i, j)] = rng.choice([0, 0, 1])
    inner = [rng.choice([0, 1]) for _ in range(P)]
    n = 2 * P + n_fixed
    sheet = [1 if v % 2 == 0 else -1 for v in range(2 * P)] + [0] * n_fixed
    orb = [v // 2 for v in range(2 * P)] + [P + f for f in range(n_fixed)]
    G = [[0] * n for _ in range(n)]
    K = [[0] * n for _ in range(n)]

    def setb(M, u, v, x):
        M[u][v] = x
        M[v][u] = x
    for i in range(P):
        if inner[i]:
            setb(G, 2 * i, 2 * i + 1, 1)
            setb(K, 2 * i, 2 * i + 1, 1)
    for i in range(P):
        for j in range(i + 1, P):
            if (i, j) in msign:
                s = msign[(i, j)]
                for M_, sg in ((G, s), (K, -s if (i, j) in Q else s)):
                    if sg == 1:
                        setb(M_, 2 * i, 2 * j, 1); setb(M_, 2 * i + 1, 2 * j + 1, 1)
                    else:
                        setb(M_, 2 * i, 2 * j + 1, 1); setb(M_, 2 * i + 1, 2 * j, 1)
            elif block.get((i, j)) == 1:
                for u in (2 * i, 2 * i + 1):
                    for v in (2 * j, 2 * j + 1):
                        setb(G, u, v, 1); setb(K, u, v, 1)
    for f in range(n_fixed):
        fv = 2 * P + f
        for i in range(P):
            if rng.random() < 0.4:
                for u in (2 * i, 2 * i + 1):
                    setb(G, u, fv, 1); setb(K, u, fv, 1)
        for g in range(f + 1, n_fixed):
            if rng.random() < 0.5:
                setb(G, fv, 2 * P + g, 1); setb(K, fv, 2 * P + g, 1)
    return G, K, orb, P + n_fixed, inner, eps, n


def check(seed, n_extra, n_fixed, odd5=False, twin4=False):
    rng = random.Random(seed)
    G, K, orb, N, inner, eps, n = build(rng, n_extra, n_fixed, odd5, twin4)
    a, b, A1, A2, C1, C2 = range(6)
    rep = {}
    for v in range(n):
        rep.setdefault(orb[v], v)
    B = [[sum(G[rep[i]][v] for v in range(n) if orb[v] == j) for j in range(N)] for i in range(N)]
    B2 = mm(B, B)
    B3 = mm(B2, B)
    x = {A1: 1, A2: -1}
    y = {C1: 1, C2: -1}

    def Delta(X):
        return sum(x[s] * y[t] * X[s][t] for s in x for t in y)
    G2, K2 = mm(G, G), mm(K, K)
    G3, K3 = mm(G2, G), mm(K2, K)
    ok = True
    # (3): tagged theta 2,2,2 with arbitrary orbit function g
    g_orb = [rng.randint(-3, 3) for _ in range(N)]
    g = [g_orb[orb[v]] for v in range(n)]
    lhs = sum(g[u] * (K2[u][v] ** 3 - G2[u][v] ** 3) for u in range(n) for v in range(n))
    rhs = -6 * eps * sum(x[s] * y[t] * (g_orb[s] + g_orb[t]) * B2[s][t] for s in x for t in y)
    ok &= (lhs == rhs)
    r3 = (lhs, rhs)
    # theta 2,2,1
    lhs1 = sum(K2[u][v] ** 2 * K[u][v] - G2[u][v] ** 2 * G[u][v] for u in range(n) for v in range(n))
    ok &= (lhs1 == -4 * eps * Delta(B))
    # theta 2,2,3: (4) with (2),(5)
    lhs4 = sum(K2[u][v] ** 2 * K3[u][v] - G2[u][v] ** 2 * G3[u][v] for u in range(n) for v in range(n))
    io = inner
    rhs4 = -4 * eps * Delta(B3) + 2 * sum(
        B2[s][t] * 2 * eps * x[s] * y[t] * (2 * io[s] + 2 * io[t] + io[a] + io[b]) for s in x for t in y)
    ok5 = (lhs4 == rhs4)
    # C4 with pendant paths i, j at opposite positions
    w = [[1] * n]
    for k in range(6):
        w.append([sum(G[u][v] * w[-1][v] for v in range(n)) for u in range(n)])
    okc = True
    for i in range(4):
        for j in range(4):
            lc = sum(w[i][u] * w[j][v] * (K2[u][v] ** 2 - G2[u][v] ** 2) for u in range(n) for v in range(n))
            dA = lambda f: f[rep[A1]] - f[rep[A2]]
            dC = lambda f: f[rep[C1]] - f[rep[C2]]
            rc = -4 * eps * (dA(w[i]) * dC(w[j]) + dA(w[j]) * dC(w[i]))
            okc &= (lc == rc)
    return ok, ok5, okc, r3, (lhs4, rhs4)


if __name__ == '__main__':
    odd5 = '--odd5' in sys.argv
    twin4 = '--twin4' in sys.argv
    fails = 0
    trials = 0
    for seed in range(300):
        rng = random.Random(10_000 + seed)
        ne = rng.randint(2, 6)
        nf = rng.randint(0, 2)
        ok, ok5, okc, r3, r4 = check(seed, ne, nf, odd5, twin4)
        trials += 1
        if not (ok and ok5 and okc):
            fails += 1
            if fails <= 5:
                print('seed', seed, 'extra', ne, 'fixed', nf, 'ok(1-3,221)', ok, 'ok(4,5)', ok5, 'okC4', okc, r3, r4)
    print('trials', trials, 'failures', fails, '(odd5)' if odd5 else '', '(twin4)' if twin4 else '')
