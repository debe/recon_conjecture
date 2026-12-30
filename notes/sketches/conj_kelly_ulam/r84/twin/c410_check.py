"""Round 84 TWIN, part D: independent check of the three hom identities behind arf_card_sums C4.10(e).

[script]; exact integers; pure graph identities (no hypomorphism, no search for anything).
Setting: pairs a, b, A1, A2, C1, C2 carry the K_{2,4} ring with sigma(W_st) = eps x_s y_t; further pairs carry
complete/empty blocks or one pendant matching block each (matching graph = ring + pendant trees); fixed
vertices are attached by complete/empty blocks.  So the Q-odd cycles are exactly the four W_st.
K = G^Q with Q = {bA1, bA2}.  Identities (for every such G, hypomorphic or not):
  (i)   hom(theta(2,2,1), K) - hom(theta(2,2,1), G) = -4  eps Delta(Abar)
  (ii)  hom(K_{2,3}, K)      - hom(K_{2,3}, G)      = -12 eps Delta(Abar^2)
  (iii) hom(C4 + pendant paths i, j at opposite vertices, K) - (same, G)
            = -4 eps [dA(w_i) dC(w_j) + dA(w_j) dC(w_i)]
The decorations are drawn from a fixed-seed generator only to vary the instance; 200 instances.
"""
import random
from twin_lib import quotient, matvec


def mm(X, Y):
    n = len(X)
    return [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def build(rng, extra_pairs, fixed, eps):
    names = ["a", "b", "A1", "A2", "C1", "C2"] + [f"e{i}" for i in range(extra_pairs)]
    P = {nm: (2 * i, 2 * i + 1) for i, nm in enumerate(names)}
    n = 2 * len(names) + fixed
    F = list(range(2 * len(names), n))
    x = {"A1": 1, "A2": -1}
    y = {"C1": 1, "C2": -1}
    sig = {}
    for s in x:
        sig["a", s] = 1
        sig["b", s] = eps * x[s]
    for t in y:
        sig["a", t] = 1
        sig["b", t] = y[t]

    def make(Q):
        A = [[0] * n for _ in range(n)]

        def add(u, v):
            A[u][v] = A[v][u] = 1
        for (h, r), sg in sig.items():
            if (h, r) in Q:
                sg = -sg
            for k in (0, 1):
                add(P[h][k], P[r][k if sg == 1 else 1 - k])
        return A, add
    G, addG = make(set())
    K, addK = make({("b", "A1"), ("b", "A2")})
    ring = set(sig) | {(r, h) for h, r in sig}
    # pendant matching blocks: every further pair gets at most one M-edge, to an earlier pair, so the
    # matching graph is the ring plus pendant trees and its only cycles are still the four W_st and the digons
    for i in range(6, len(names)):
        if rng.random() < 0.6:
            p, q = names[i], names[rng.randrange(i)]
            sg = rng.choice((1, -1))
            for k in (0, 1):
                addG(P[p][k], P[q][k if sg == 1 else 1 - k]); addK(P[p][k], P[q][k if sg == 1 else 1 - k])
            ring |= {(p, q), (q, p)}
    for i, p in enumerate(names):
        if rng.random() < 0.5:
            addG(*P[p]); addK(*P[p])
        for q in names[i + 1:]:
            if (p, q) in ring:
                continue
            if rng.random() < 0.5:
                for u in P[p]:
                    for v in P[q]:
                        addG(u, v); addK(u, v)
        for f in F:
            if rng.random() < 0.5:
                for u in P[p]:
                    addG(u, f); addK(u, f)
    for i, f in enumerate(F):
        for g in F[i + 1:]:
            if rng.random() < 0.5:
                addG(f, g); addK(f, g)
    tau = [v ^ 1 for v in range(2 * len(names))] + F
    return G, K, tau, P


def homs(A, imax):
    n = len(A)
    A2 = mm(A, A)
    w = [[1] * n]
    for _ in range(imax):
        w.append(matvec(A, w[-1]))
    th = sum(A2[u][v] ** 2 * A[u][v] for u in range(n) for v in range(n))
    k23 = sum(A2[u][v] ** 3 for u in range(n) for v in range(n))
    c4 = {(i, j): sum(w[i][u] * A2[u][v] ** 2 * w[j][v] for u in range(n) for v in range(n))
          for i in range(imax + 1) for j in range(imax + 1)}
    return th, k23, c4


def main():
    rng = random.Random(84)
    bad = 0
    nz = [0, 0, 0]
    for inst in range(200):
        eps = rng.choice((1, -1))
        G, K, tau, P = build(rng, rng.randint(0, 4), rng.randint(0, 2), eps)
        orbs, Ab = quotient(G, tau)
        idx = {o: i for i, o in enumerate(orbs)}
        o = {nm: idx[tuple(sorted(P[nm]))] for nm in ("A1", "A2", "C1", "C2")}
        Ab2 = mm(Ab, Ab)

        def Delta(X):
            return (X[o["A1"]][o["C1"]] - X[o["A1"]][o["C2"]] - X[o["A2"]][o["C1"]] + X[o["A2"]][o["C2"]])
        imax = 3
        N = len(orbs)
        w = [[1] * N]
        for _ in range(imax):
            w.append(matvec(Ab, w[-1]))
        dA = [v[o["A1"]] - v[o["A2"]] for v in w]
        dC = [v[o["C1"]] - v[o["C2"]] for v in w]
        tG, kG, cG = homs(G, imax)
        tK, kK, cK = homs(K, imax)
        ok = (tK - tG == -4 * eps * Delta(Ab)) and (kK - kG == -12 * eps * Delta(Ab2))
        for (i, j) in cG:
            ok = ok and (cK[i, j] - cG[i, j] == -4 * eps * (dA[i] * dC[j] + dA[j] * dC[i]))
        bad += not ok
        nz[0] += tK != tG
        nz[1] += kK != kG
        nz[2] += any(cK[k] != cG[k] for k in cG)
    print(f"instances 200, failures {bad}; instances with a non-zero difference: (i) {nz[0]}, (ii) {nz[1]}, (iii) {nz[2]}")


main()
