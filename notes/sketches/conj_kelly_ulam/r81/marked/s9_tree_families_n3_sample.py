# S9. Kill test of the "next missing statement" at n = 3 by sampling: random families (f_z) of
# automorphisms of the binary tree on {0,1}^3 (|W_3| = 128) with z -> f_z(z) a uniformly random bijection
# (f_z uniform among the tree automorphisms with f_z(z) = sigma(z)).
# For each family: capable holes; if all 8 are capable, enumerate the graphs admitting the family
# and look for one with a defect at every hole.  (Dowd 2016 excludes coloured seeds on 8 vertices,
# not graphs in which every card map of a tree system has a defect.)
import sys, random, itertools
import numpy as np
from collections import Counter
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
seed, count = int(sys.argv[1]), int(sys.argv[2])
rng = random.Random(seed)
n, p = 3, 8
X = np.arange(p)
def random_aut(z, w):
    # portrait: one flip bit per internal node (7 nodes), node = (depth, prefix); the flips on the
    # path to z are forced so that z goes to w
    port = {(d, pre): rng.randint(0, 1) for d in range(n) for pre in range(1 << d)}
    for d in range(n):
        port[(d, z & ((1 << d) - 1))] = ((z >> d) & 1) ^ ((w >> d) & 1)
    img = []
    for x in range(p):
        y = 0
        for d in range(n):
            pre = x & ((1 << d) - 1)
            y |= (((x >> d) & 1) ^ port[(d, pre)]) << d
        img.append(y)
    return img
iu, iv = np.triu_indices(p, 1); npairs = len(iu)
PI = np.zeros((p, p), dtype=np.int64); PI[iu, iv] = np.arange(npairs); PI[iv, iu] = np.arange(npairs)
stat = Counter(); hits = 0
done = 0
while done < count:
    sig = list(range(p)); rng.shuffle(sig)
    F = np.array([random_aut(z, sig[z]) for z in range(p)])
    assert all(int(F[z][z]) == sig[z] for z in range(p))
    done += 1
    rows, cols = [], []
    for z in range(p):
        keep = (iu != z) & (iv != z)
        rows.append(PI[iu[keep], iv[keep]]); cols.append(PI[F[z][iu[keep]], F[z][iv[keep]]])
    rows = np.concatenate(rows); cols = np.concatenate(cols)
    nc, lab = connected_components(coo_matrix((np.ones(len(rows)), (rows, cols)), shape=(npairs, npairs)), directed=False)
    cap = sum(1 for z in range(p) if np.any(lab[PI[z, X[X != z]]] != lab[PI[F[z][z], F[z][X[X != z]]]]))
    stat[cap] += 1
    if cap == p and nc <= 16:
        for bits in range(1, (1 << nc) - 1):
            on = np.array([(bits >> o) & 1 for o in range(nc)])
            A = np.zeros((p, p), dtype=np.int64); A[iu, iv] = on[lab]; A[iv, iu] = on[lab]
            if all(not np.array_equal(A[z], A[F[z][z]][F[z]]) for z in range(p)):
                hits += 1
                if hits <= 3:
                    print('WITNESS: family', F.tolist(), 'edges', [(int(a), int(b)) for a, b in zip(iu, iv) if on[lab[PI[a, b]]]])
                break
print(f'seed {seed}: {count} random families; distribution of the number of capable holes: {sorted(stat.items())}; '
      f'families with a graph having a defect at every hole: {hits}')
