import sys, itertools, collections
sys.path.insert(0, "/tmp/claude-1000/s/425738153279/scratchpad")
import wit_build as W
n, A, mset = W.build(0)
NP = 9
tau = lambda x: x ^ 1 if x < 2 * NP else x
rep = lambda x: min(x, tau(x))
Q = {frozenset((0, 2)), frozenset((0, 4))}
D = lambda x, y: rep(x) != rep(y) and frozenset((rep(x), rep(y))) in Q
B = [[int(bool(A[x][y]) != D(x, y)) if x != y else 0 for y in range(n)] for x in range(n)]
dele = lambda M, S: [[M[i][j] for j in range(len(M)) if j not in S] for i in range(len(M)) if i not in S]
for m in (3,):
    mG = collections.Counter(W.charpoly(dele(A, set(S))) for S in itertools.combinations(range(n), m))
    mK = collections.Counter(W.charpoly(dele(B, set(S))) for S in itertools.combinations(range(n), m))
    d = {p: (mG[p], mK[p]) for p in set(mG) | set(mK) if mG[p] != mK[p]}
    print(m, "equal:", mG == mK, "differing polys:", len(d))
    for p, c in list(d.items())[:4]: print(c, p)
    # tau-orbit structure of S for subsets whose charpoly differs pointwise
    pw = [S for S in itertools.combinations(range(n), m) if W.charpoly(dele(A, set(S))) != W.charpoly(dele(B, set(S)))]
    print("pointwise differing triples:", len(pw), pw[:6])
