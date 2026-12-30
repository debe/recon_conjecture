"""glueCount is outside the linear span of pattern counts below n vertices: the alternating sum over
sub-edge-sets of one glued pattern X on n vertices kills hom(F,.) for every |F| < n, not glueCount."""
import itertools

def homs(F, k, Y, n):
    return [p for p in itertools.product(range(n), repeat=k) if all(Y[p[a]][p[b]] for a, b in F)]

def glue(F1, k1, F2, k2, Y, n):
    A = [0] * n
    B = [0] * n
    for p in homs(F1, k1, Y, n):
        for x in p: A[x] += 1
    for p in homs(F2, k2, Y, n):
        for x in p: B[x] += 1
    return sum(x * y for x, y in zip(A, B))

def subs(X, n):
    for r in range(len(X) + 1):
        for S in itertools.combinations(X, r):
            Y = [[0] * n for _ in range(n)]
            for a, b in S: Y[a][b] = Y[b][a] = 1
            yield (-1) ** (len(X) - r), Y

C3 = [(0, 1), (1, 2), (2, 0)]
LO = C3 + [(2, 3)]
K2 = [(0, 1)]

def test(F1, k1, F2, k2, X, n):
    assert k1 + k2 == n + 1 and k1 < n and k2 < n
    Ys = list(subs(X, n))
    g = sum(s * glue(F1, k1, F2, k2, Y, n) for s, Y in Ys)
    bad = cnt = 0
    for k in range(1, n):
        pr = list(itertools.combinations(range(k), 2))
        for r in range(len(pr) + 1):
            for F in itertools.combinations(pr, r):
                cnt += 1
                bad += sum(s * len(homs(F, k, Y, n)) for s, Y in Ys) != 0
    print(f"n={n}: alternating sum of glueCount = {g}; nonzero among {cnt} labelled patterns on < n vertices: {bad}")

test(C3, 3, K2, 2, LO, 4)
test(LO, 4, K2, 2, LO + [(3, 4)], 5)
