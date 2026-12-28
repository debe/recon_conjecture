# Gauged variant: 4 colours {0,1,2,3}; per-card colour swap 1<->2 allowed (the MDS shape:
# unordered pair of marks {A,C}: colour 1 = A only, 2 = C only, 3 = both, 0 = neither).
# Hypothesis: equal multisets of cards up to (coloured iso, optional swap per card).
# Conclusion tested: coloured isomorphic up to one global swap.
import sys, itertools, numpy as np
sys.path.insert(0, "/tmp/claude-1000/s/425738153279/scratchpad/kt")
from colrc import apply_perm, delete, reps
SW = {0:0,1:2,2:1,3:3}
def swapped(c, masks):
    n = len(c); d = [SW[x] for x in c]
    order = sorted(range(n), key=lambda i:(d[i],i))   # new position k holds old vertex order[k]
    p = [0]*n
    for k,i in enumerate(order): p[i] = k
    return tuple(d[i] for i in order), apply_perm(masks, n, p)
def run(n, two_only=False):
    cid = {}
    def cidx(c):
        if c not in cid: cid[c] = len(cid)
        return cid[c]
    SH = 1 << 22
    decks = []; classes = []
    N = 1 << (n*(n-1)//2); ar = np.arange(N, dtype=np.int64)
    for counts in itertools.product(range(n+1), repeat=4):
        if sum(counts) != n: continue
        if two_only and (counts[0] or counts[3]): continue
        c = tuple(col for col,k in enumerate(counts) for _ in range(k))
        keys = np.empty((N,n), dtype=np.int64)
        for v in range(n):
            cv = c[:v]+c[v+1:]; mv = delete(ar,n,v)
            k1 = cidx(cv)*SH + reps(cv)[mv]
            cs, ms = swapped(cv, mv); k2 = cidx(cs)*SH + reps(cs)[ms]
            keys[:,v] = np.minimum(k1,k2)
        keys.sort(axis=1)
        g1 = cidx(c)*SH + reps(c)[ar]; cs, ms = swapped(c, ar); g2 = cidx(cs)*SH + reps(cs)[ms]
        decks.append(keys); classes.append(np.minimum(g1,g2))
    K = np.concatenate(decks); C = np.concatenate(classes)
    order = np.lexsort(K.T[::-1]); ks = K[order]; cs_ = C[order]
    same = np.all(ks[1:]==ks[:-1], axis=1); viol = same & (cs_[1:]!=cs_[:-1])
    inv = {v:k for k,v in cid.items()}
    print('gauged n=%d (two_only=%s): classes %d, collisions %d' % (n, two_only, len(np.unique(C)), int(viol.sum())))
    for i in np.nonzero(viol)[0][:6]:
        a,b = int(cs_[i]), int(cs_[i+1])
        print('   e.g.', inv[a//SH], bin(a%SH), ' vs ', inv[b//SH], bin(b%SH))
    sys.stdout.flush()
if __name__ == '__main__':
    for n in range(2, int(sys.argv[1])+1): run(n)
