# S5. Prefix-mask card systems whose masks depend on the top bit of the hole (so that the card maps
# of the two leaves of a sibling pair differ: no two-hole maps by construction).
#   f_z(x) = x XOR m^{e}_k,  e = top bit of z,  k = k(x, z);  (s^0, t^0), (s^1, t^1) as in S4,
#   with s^0, s^1 equal on the top bit (so that z -> z' is a bijection).
# mode A: t shared, s^0, s^1 free.   mode B: s shared, t^0, t^1 free.   mode F: everything free.
# Reports tameness as in S4; for candidates (every hole defect-capable and more than one colour
# class) it enumerates the graphs that admit the system (unions of pair orbits, at most 2^16) and
# tests whether (X; c) and (X; c') are isomorphic (c = finest colouring carried by the system).
import sys, itertools
import numpy as np
from collections import Counter
import s4_prefix_mask_scan as S
from s4_prefix_mask_scan import n, p, X, K, iu, iv, PI, npairs, analyse
from cstruct import iso
mode = sys.argv[4] if len(sys.argv) > 4 else 'A'
part, nparts = S.part, S.nparts

def masks(s, t):
    m = np.zeros(n + 1, dtype=np.int64)
    for k in range(n + 1):
        v = 0
        for i in range(n):
            v |= (s[i] if i <= k else t[k][i - k - 1]) << i
        m[k] = v
    return m

def system2(s0, t0, s1, t1):
    m0, m1 = masks(s0, t0), masks(s1, t1)
    top = (X >> (n - 1)) & 1
    F = np.where(top[:, None] == 0, X[None, :] ^ m0[K], X[None, :] ^ m1[K])
    return F

tl = [n - k - 1 for k in range(n - 1)]
allS = list(itertools.product((0, 1), repeat=n))
allT = list(itertools.product(*[itertools.product((0, 1), repeat=L) for L in tl]))
def gen():
    if mode == 'A':
        for s0 in allS:
            for s1 in allS:
                if s0[-1] == s1[-1]:
                    for t in allT:
                        yield s0, t, s1, t
    elif mode == 'B':
        for s in allS:
            for t0 in allT:
                for t1 in allT:
                    yield s, t0, s, t1
    else:
        for s0 in allS:
            for s1 in allS:
                if s0[-1] == s1[-1]:
                    for t0 in allT:
                        for t1 in allT:
                            yield s0, t0, s1, t1

def seeds(F, nc, lab, clab):
    """All graphs admitting the system; returns (#graphs with a defect at every hole, #seeds)."""
    if nc > 16:
        return None
    c = [int(clab[x]) for x in range(p)]
    cp = [int(clab[p + x]) for x in range(p)]
    ndef = nseed = 0
    for bits in range(1, (1 << nc) - 1):
        on = np.array([(bits >> o) & 1 for o in range(nc)])
        A = np.zeros((p, p), dtype=np.int64)
        A[iu, iv] = on[lab]; A[iv, iu] = on[lab]
        alld = True
        for z in range(p):
            if np.array_equal(A[z], A[F[z][z]][F[z]]):
                alld = False; break
        if not alld:
            continue
        ndef += 1
        M = A.tolist()
        if not iso((M, c), (M, cp)):
            nseed += 1
            print('   SEED CANDIDATE: orbits on', bits, 'c', c, "c'", cp)
    return ndef, nseed

stat = Counter(); cands = 0; twohole = 0; res = Counter()
for idx, (s0, t0, s1, t1) in enumerate(gen()):
    if idx % nparts != part:
        continue
    F = system2(s0, t0, s1, t1)
    # is some card map shared by two holes?
    shared = any(np.array_equal(F[z], F[z ^ (p >> 1)]) for z in range(p))
    nc, lab, capable, ncol, clab = analyse(F)
    key = ('all holes defect-capable' if capable == p else
           ('some holes capable' if capable else 'tame'), 'colours>1' if ncol > 1 else 'colours=1',
           'shared maps' if shared else 'no shared map')
    stat[key] += 1
    if capable == p and ncol > 1:
        cands += 1
        r = seeds(F, nc, lab, clab)
        res[(nc, ncol, r)] += 1
print(f'n={n} mode {mode} part {part}/{nparts}:')
for k, v in sorted(stat.items()):
    print('  ', k, v)
print('candidates:', cands)
for k, v in sorted(res.items(), key=str):
    print('   pair-orbits=%d colour-classes=%d (graphs with a defect at every hole, seeds)=%s : %d systems' % (*k, v))
