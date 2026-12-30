#!/usr/bin/env python3
"""Round 88 MOSTBLIND: the open chain i - j - z alone (no closing path): which mate patterns are consistent
for the three card maps phi (hole ti), psi (hole tj), chi (hole tz; twist moved to j z)?
Also the chain with single holes dropped, to locate the conflict."""
import itertools
from mb import Design
def chain(ichi, jchi, zphi, holes=('phi', 'psi', 'chi')):
    pairs = [('ti', 'i'), ('tj', 'j'), ('tz', 'z')]
    fixed = ['ia', 'ib', 'ja', 'jb', 'za']
    D = Design([v for p in pairs for v in p] + fixed, pairs, Q=[('i', 'j')])
    def line(B, t):
        c = (f't{B}', B, f'{B}{t[1]}'); return tuple(reversed(c)) if t.endswith('-') else c
    phi = D.perm(cycles=[line('j', 'La+'), line('z', zphi)])
    psi = D.perm(cycles=[line('i', 'La+')])
    chi = D.perm(cycles=[line('j', jchi), line('i', ichi)])
    chiK = D.comp(chi, D.switch(['j']))
    H = {'phi': ('ti', phi), 'psi': ('tj', psi), 'chi': ('tz', chiK)}
    for h in holes:
        u, f = H[h]; D.hole(u, f); D.hole(u[1:], D.conj(f))
    D.matching('i', 'j'); D.matching('j', 'z')
    return D
for holes in (('phi', 'psi', 'chi'), ('phi', 'chi'), ('psi', 'chi'), ('phi', 'psi')):
    res = [(a, b, c) for a in ('La+', 'La-', 'Lb+', 'Lb-') for b in ('La+', 'Lb+') for c in ('La+', 'La-')
           if chain(a, b, c, holes).S.ok]
    print(holes, 'consistent (i under chi, j under chi, z under phi):', res)
