# Coloured binary structures (graphs or digraphs with vertex colours): exact isomorphism by
# joint colour refinement plus individualisation, and ordered-coloured decks.
# A structure is (M, col): M[i][j] is the type of the ordered pair (i, j) (0/1 for arcs; a graph
# has M symmetric), col[i] any hashable vertex colour.  No enumeration of graphs anywhere.
import sys
sys.setrecursionlimit(100000)


def _joint_refine(S1, S2, c1, c2):
    (M1, _), (M2, _) = S1, S2
    n = len(c1)
    while True:
        sig1 = [(c1[v], tuple(sorted((M1[v][u], M1[u][v], c1[u]) for u in range(n) if u != v)))
                for v in range(n)]
        sig2 = [(c2[v], tuple(sorted((M2[v][u], M2[u][v], c2[u]) for u in range(n) if u != v)))
                for v in range(n)]
        names = {s: k for k, s in enumerate(sorted(set(sig1) | set(sig2)))}
        d1 = [names[s] for s in sig1]
        d2 = [names[s] for s in sig2]
        if sorted(d1) != sorted(d2):
            return None
        if len(set(d1)) == len(set(c1)) and len(set(d2)) == len(set(c2)):
            return d1, d2
        c1, c2 = d1, d2


def _search(S1, S2, c1, c2, count, limit):
    r = _joint_refine(S1, S2, c1, c2)
    if r is None:
        return 0
    c1, c2 = r
    n = len(c1)
    cells = {}
    for v in range(n):
        cells.setdefault(c1[v], []).append(v)
    big = [c for c in cells.values() if len(c) > 1]
    if not big:
        inv = {c2[v]: v for v in range(n)}
        f = [inv[c1[v]] for v in range(n)]
        M1, M2 = S1[0], S2[0]
        ok = all(M1[i][j] == M2[f[i]][f[j]] for i in range(n) for j in range(n) if i != j)
        return 1 if ok else 0
    cell = min(big, key=len)
    v = cell[0]
    col = c1[v]
    total = 0
    fresh = max(max(c1), max(c2)) + 1
    cand = [u for u in range(n) if c2[u] == col]
    if not count:
        # Twin pruning (existence search only): if the candidates are pairwise twins in S2,
        # swapping two of them is an automorphism of S2 fixing every cell, so one suffices.
        M2 = S2[0]
        f0 = cand[0]
        if all(M2[u][f0] == M2[f0][u] and
               all(M2[u][w] == M2[f0][w] and M2[w][u] == M2[w][f0]
                   for w in range(n) if w != u and w != f0)
               for u in cand[1:]):
            cand = cand[:1]
    for u in cand:
        e1 = list(c1); e1[v] = fresh
        e2 = list(c2); e2[u] = fresh
        total += _search(S1, S2, e1, e2, count, limit)
        if not count and total:
            return total
        if limit and total >= limit:
            return total
    return total


def _init(S1, S2):
    names = {s: k for k, s in enumerate(sorted(set(map(repr, S1[1])) | set(map(repr, S2[1]))))}
    return [names[repr(c)] for c in S1[1]], [names[repr(c)] for c in S2[1]]


def iso(S1, S2):
    if len(S1[1]) != len(S2[1]):
        return False
    if len(S1[1]) == 0:
        return True
    c1, c2 = _init(S1, S2)
    if sorted(c1) != sorted(c2):
        return False
    return _search(S1, S2, c1, c2, False, 0) > 0


def count_isos(S1, S2, limit=0):
    c1, c2 = _init(S1, S2)
    if sorted(c1) != sorted(c2):
        return 0
    return _search(S1, S2, c1, c2, True, limit)


def card(S, z):
    M, col = S
    keep = [v for v in range(len(col)) if v != z]
    return [[M[i][j] for j in keep] for i in keep], [col[i] for i in keep]


def common_cards(S1, S2):
    """Size of the multiset intersection of the two decks (exact: isomorphism is an equivalence)."""
    n = len(S1[1])
    d2 = [card(S2, z) for z in range(n)]
    used = [False] * n
    common = 0
    for z in range(n):
        a = card(S1, z)
        for k in range(n):
            if not used[k] and iso(a, d2[k]):
                used[k] = True
                common += 1
                break
    return common


def from_edges(n, edges, col=None, directed=False):
    M = [[0] * n for _ in range(n)]
    for (i, j) in edges:
        M[i][j] = 1
        if not directed:
            M[j][i] = 1
    return M, (list(col) if col is not None else [0] * n)


def bicolour(S, A, C):
    """(K; A, C) as a vertex-coloured structure: colour = (in A, in C)."""
    M, col = S
    return M, [(col[v], v in A, v in C) for v in range(len(col))]


def add_twins(S, spec):
    """spec: list of (count, set N, tag).  Adds `count` new mutually non-adjacent vertices with
    neighbourhood N (for digraphs: arcs from the new vertex to N).  New vertices get the same
    vertex colour as old ones (uncoloured result)."""
    M, col = S
    n = len(col)
    tot = n + sum(c for c, _, _ in spec)
    M2 = [[0] * tot for _ in range(tot)]
    sym = all(M[i][j] == M[j][i] for i in range(n) for j in range(n))
    for i in range(n):
        for j in range(n):
            M2[i][j] = M[i][j]
    k = n
    for cnt, N, _ in spec:
        for _ in range(cnt):
            for w in N:
                M2[k][w] = 1
                if sym:
                    M2[w][k] = 1
            k += 1
    return M2, [0] * tot
