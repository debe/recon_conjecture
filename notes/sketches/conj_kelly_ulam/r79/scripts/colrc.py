# Kill test for the coloured reconstruction statement ColRC(n) and its gauged variant.
# Exhaustive over all vertex-coloured graphs on n vertices (colours are names).
import sys, itertools, numpy as np
def pairs(n): return [(i,j) for i in range(n) for j in range(i+1,n)]
def pidx(n): return {p:k for k,p in enumerate(pairs(n))}
def apply_perm(masks, n, p):
    # vertex i -> p[i]
    ix = pidx(n); out = np.zeros_like(masks)
    for (i,j),k in ix.items():
        a,b = sorted((p[i],p[j])); out |= ((masks>>k)&1) << ix[(a,b)]
    return out
def delete(masks, n, v):
    ix = pidx(n); jx = pidx(n-1); out = np.zeros_like(masks)
    for (i,j),k in ix.items():
        if v in (i,j): continue
        a = i-(i>v); b = j-(j>v); out |= ((masks>>k)&1) << jx[(a,b)]
    return out
_rep = {}
def reps(c):
    # orbit representatives (min mask) under the Young subgroup of colour vector c (sorted tuple)
    if c in _rep: return _rep[c]
    n = len(c); N = 1 << (n*(n-1)//2); ar = np.arange(N, dtype=np.int64); rep = ar.copy()
    gens = []
    for i in range(n-1):
        if c[i]==c[i+1]:
            p = list(range(n)); p[i],p[i+1] = p[i+1],p[i]; gens.append(apply_perm(ar, n, p))
    while True:
        old = rep.copy()
        for g in gens: rep = np.minimum(rep, rep[g])
        rep = rep[rep]
        if np.array_equal(old, rep): break
    _rep[c] = rep; return rep
def partitions(n, mx=None):
    mx = mx or n
    if n==0: yield (); return
    for k in range(min(n,mx),0,-1):
        for r in partitions(n-k,k): yield (k,)+r
def colrc(n):
    bad = 0; tot = 0
    for part in partitions(n):
        c = tuple(col for col,k in enumerate(part) for _ in range(k))
        N = 1 << (n*(n-1)//2); ar = np.arange(N, dtype=np.int64); R = reps(c)
        cvs = sorted({c[:v]+c[v+1:] for v in range(n)}); cid = {cv:i for i,cv in enumerate(cvs)}
        keys = np.empty((N,n), dtype=np.int64)
        for v in range(n):
            cv = c[:v]+c[v+1:]; keys[:,v] = cid[cv]*(1<<22) + reps(cv)[delete(ar,n,v)]
        keys.sort(axis=1)
        order = np.lexsort(keys.T[::-1]); ks = keys[order]; rs = R[order]
        same = np.all(ks[1:]==ks[:-1], axis=1); viol = same & (rs[1:]!=rs[:-1])
        tot += len(np.unique(R))
        if viol.any():
            bad += int(viol.sum()); i = int(np.argmax(viol))
            print('  VIOLATION', n, c, 'masks', int(order[i]), int(order[i+1]), 'pairs', pairs(n))
    print('ColRC n=%d: coloured iso classes %d, deck collisions between classes: %d' % (n,tot,bad)); sys.stdout.flush()
if __name__ == '__main__':
    for n in range(2, int(sys.argv[1])+1): colrc(n)
