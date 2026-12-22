# Control for the pendant-path padding of notebook Claim 3 (second shape of the same reduction):
#   G<a,c> = S + pendant path with a new vertices at x + pendant path with c new vertices at y,
#   S = K + x(A) + y(C).
# Run (i) in the digraph world on the seed (T_2; O, E) (new vertex x has out-arcs to O; the
# pendant paths are undirected, i.e. arcs both ways), where the first failing level must be a
# hypomorphic non-isomorphic pair, and (ii) on the achiral graph control C5.
from cstruct import *

def T(n):
    p = 2 ** n
    def odd(z):
        s = 1 if z > 0 else -1
        z = abs(z)
        while z % 2 == 0:
            z //= 2
        return s * z
    M = [[0] * p for _ in range(p)]
    for i in range(1, p + 1):
        for j in range(1, p + 1):
            if i != j and odd(j - i) % 4 == 1:
                M[i - 1][j - 1] = 1
    return M, [0] * p

def pad(S, A, C, a, c, directed):
    M, _ = S
    k = len(M)
    n = k + 2 + a + c
    N = [[0] * n for _ in range(n)]
    for i in range(k):
        for j in range(k):
            N[i][j] = M[i][j]
    x, y = k, k + 1
    for w in A:
        N[x][w] = 1
        if not directed:
            N[w][x] = 1
    for w in C:
        N[y][w] = 1
        if not directed:
            N[w][y] = 1
    nxt = k + 2
    for root, length in ((x, a), (y, c)):
        prev = root
        for _ in range(length):
            N[prev][nxt] = N[nxt][prev] = 1
            prev = nxt
            nxt += 1
    return N, [0] * n

def run(name, S, A, C, directed):
    print(name)
    for (a, c) in [(1, 0), (2, 0), (2, 1), (3, 1), (3, 2)]:
        G = pad(S, A, C, a, c, directed)
        H = pad(S, C, A, a, c, directed)
        n = len(G[1])
        print(f'   level <{a},{c}> order {n}: isomorphic {iso(G, H)}, common cards {common_cards(G, H)}/{n}')

S = T(2)
run('digraph seed (T_2; O, E), path padding', S, {0, 2}, {1, 3}, True)
C5 = from_edges(5, [(i, (i + 1) % 5) for i in range(5)])
run('graph control C5, A={2,3,4}, C={0,1,2}', C5, {2, 3, 4}, {0, 1, 2}, False)
