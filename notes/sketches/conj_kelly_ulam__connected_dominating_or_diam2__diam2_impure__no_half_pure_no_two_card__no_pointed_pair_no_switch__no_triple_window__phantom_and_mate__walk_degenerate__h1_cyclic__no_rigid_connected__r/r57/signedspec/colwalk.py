#!/usr/bin/env python3
"""Round 57 signedspec: degree-coloured walk counts of the cards (one witness per run).
For a graph C let cw(C; d_0 d_1 ... d_k) = number of walks u_0 u_1 ... u_k in C with deg_C(u_t) = d_t.
These are the homomorphism counts of caterpillars; they sit strictly between walk counts and
colour refinement.  Two graphs agree on ALL words iff the difference weighted automaton is zero,
which is decided exactly by linear algebra (forward space, dimension <= |V(C)| + |V(C')|).
Also: least word length at which they differ, and the same test for the pure walk counts."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from profile_lib import *
P = (1 << 61) - 1

def reduce_into(basis, x):
    x = x[:]
    for piv, b in basis:
        if x[piv]:
            f = x[piv]
            x = [(a - f * c) % P for a, c in zip(x, b)]
    for t, a in enumerate(x):
        if a:
            inv = pow(a, P - 2, P)
            return (t, [(c * inv) % P for c in x])
    return None

def first_diff(CG, CK, coloured=True):
    """least k such that some word of length k+1 has different counts; None if all agree."""
    m = len(CG); N = 2 * m
    A = [[0] * N for _ in range(N)]
    for a in range(m):
        for b in range(m):
            A[a][b] = CG[a][b]; A[m + a][m + b] = CK[a][b]
    deg = [sum(r) for r in A]
    cols = sorted(set(deg)) if coloured else [None]
    mask = lambda x, d: x if d is None else [a if deg[t] == d else 0 for t, a in enumerate(x)]
    eta = [1] * m + [P - 1] * m
    basis = []; frontier = []
    for d in cols:
        x = mask([1] * N, d)
        if sum(a * b for a, b in zip(x, eta)) % P: return 0
        r = reduce_into(basis, x)
        if r: basis.append(r); frontier.append(x)
    k = 0
    while frontier:
        k += 1; new = []
        for x in frontier:
            y = [sum(x[a] * A[a][b] for a in range(N) if x[a]) % P for b in range(N)]
            for d in cols:
                z = mask(y, d)
                if sum(a * b for a, b in zip(z, eta)) % P: return k
                r = reduce_into(basis, z)
                if r: basis.append(r); new.append(z)
        frontier = new
    return None

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "W2"
    if which == "W2":
        H = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]
        NP = 8
        medges = {(r, 4 + c): H[r][c] for r in range(4) for c in range(4)}
        Q = [(1, 5), (1, 6), (2, 5), (2, 6)]
        n, adj = build(NP, medges, 0, 3, 0.5, 0.5)
        K = twist(adj, NP, Q)
        S = {1, 4, 6}
        Qcut = [e for e in medges if (e[0] in S) != (e[1] in S)]
        Kc = twist(adj, NP, Qcut)
        print("witness W2 (decorated Hadamard K44, n = %d), non-cut Q:" % n)
        res = {v: first_diff(card(adj, v), card(K, v)) for v in range(n)}
        print("  degree-coloured walks: least differing walk length per card:", res)
        res0 = {v: first_diff(card(adj, v), card(K, v), coloured=False) for v in range(n)}
        print("  plain walk counts: least differing walk length per card:", res0)
        print("  whole graphs G vs K, coloured:", first_diff(adj, K), "; plain:", first_diff(adj, K, coloured=False))
        resc = {v: first_diff(card(adj, v), card(Kc, v)) for v in range(n)}
        print("sanity, cut Q: coloured walks differ at cards:", [v for v in resc if resc[v] is not None])
