# S5b. Structure of the defect-capable set of holes in the hole-dependent prefix-mask family (S5).
# usage: python3 s5b_capable_structure.py n 0 1 MODE
import sys
import numpy as np
from collections import Counter
import s5_zdep_scan as Z   # runs the scan summary once (cheap for n = 3; for n = 4 use mode A/B)
from s4_prefix_mask_scan import n, p, X, PI, iu, iv, analyse
dist = Counter(); example = None
for idx, (s0, t0, s1, t1) in enumerate(Z.gen()):
    F = Z.system2(s0, t0, s1, t1)
    nc, lab, capable, ncol, clab = analyse(F)
    if capable:
        cap = tuple(z for z in range(p)
                    if np.any(lab[PI[z, X[X != z]]] != lab[PI[F[z][z], F[z][X[X != z]]]]))
        # level (first differing bit) of the star pairs that can carry the defect
        lev = set()
        for z in cap:
            for u in range(p):
                if u != z and lab[PI[z, u]] != lab[PI[F[z][z], F[z][u]]]:
                    lev.add(int(Z.K[z][u]))
        dist[(len(cap), tuple(sorted(lev)), nc, ncol)] += 1
        if example is None:
            example = (s0, t0, s1, t1, cap, nc, ncol, lab.copy(), F.copy())
print('distribution of (number of capable holes, levels of defect pairs, pair orbits, colour classes):')
for k, v in sorted(dist.items()):
    print('  ', k, v)
if example:
    s0, t0, s1, t1, cap, nc, ncol, lab, F = example
    print('example: s0', s0, 't0', t0, 's1', s1, 't1', t1)
    print('  capable holes', [format(z, f'0{n}b')[::-1] for z in cap], '(bits listed lowest first)')
    for o in range(nc):
        prs = [(format(int(a), f'0{n}b')[::-1], format(int(b), f'0{n}b')[::-1]) for a, b in zip(iu, iv) if lab[PI[a, b]] == o]
        print('  pair orbit', o, 'size', len(prs), prs[:6], '...' if len(prs) > 6 else '')
