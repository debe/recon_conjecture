#!/usr/bin/env python3
"""Round 88 MOSTBLIND, design D5TC: the couple of r85 design5 (mechanism M3) combined with a twin cloud (M2).

M3 part (as design5): pair i = {ta, a} with mate fp is a psi-line, pair j = {tc, c} with mate f is a phi-line;
psi-lines X = (x0 x1 x2), tX = (tx0 tx2 tx1) [pairs {x_k, tx_k}], phi-lines Y, tY likewise.  phi is the card
map at ta, psi at tc; Q = {i j}.
Swap pair: two point pairs w = {w, tw}, v = {v, tv}, both matched to the pair of x1 and to the pair of y1,
with opposite sign on the y side.  The transposition (w v) of the quotient carries [Q]: with X = {j, Y-pairs},
Q + {blocks w-Y, v-Y} = delta(X) because every block between the y side and the x side other than i j and
those at w, v is forced to be a non-matching.
Cloud on (R, S) = (w, v): slots 0, al, be, ga; slot 0 = one fixed vertex z, the others twin pairs.
Designed blind holes: ta, a, tc, c (M3) and the twins of slots al, be (M2).  Closed walk of M:
i - j - y1 - w - x1 - i (odd for Q), and the same through v with the opposite sign.
usage: d5tc.py [extra=2] [seeds=600] [out]"""
import sys
from mb import Design
extra = int(sys.argv[1]) if len(sys.argv) > 1 else 2
seeds = int(sys.argv[2]) if len(sys.argv) > 2 else 600
out = sys.argv[3] if len(sys.argv) > 3 else None
pairs = [('ta', 'a'), ('tc', 'c')]
pairs += [(f'x{k}', f'tx{k}') for k in range(3)] + [(f'y{k}', f'ty{k}') for k in range(3)]
pairs += [('w', 'tw'), ('v', 'tv')] + [(f'q{s}', f"q{s}'") for s in ('al', 'be', 'ga')]
fixed = ['fp', 'f', 'z'] + [f'e{k}' for k in range(extra)]
names = [v for p in pairs for v in p] + fixed
D = Design(names, pairs, Q=[('a', 'c')])
phi = D.perm(cycles=[('tc', 'c', 'f'), ('y0', 'y1', 'y2'), ('ty0', 'ty2', 'ty1')])
psi = D.perm(cycles=[('ta', 'a', 'fp'), ('x0', 'x1', 'x2'), ('tx0', 'tx2', 'tx1')])
D.hole('ta', phi); D.hole('a', D.conj(phi)); D.hole('tc', psi); D.hole('c', D.conj(psi))
D.matching('a', 'c'); D.matching('a', 'x1'); D.matching('c', 'y1')
D.matching('x1', 'w'); D.matching('w', 'y1'); D.matching('x1', 'v'); D.matching('v', 'ty1')
side_i = ['ta'] + [f'x{k}' for k in range(3)]; side_j = ['tc'] + [f'y{k}' for k in range(3)]
cloud = [f'q{s}' for s in ('al', 'be', 'ga')]
def nonmatch(p, q):
    i, j = D.ix[p], D.ix[q]; D.S.eq((i, j), (i, D.tau[j]))
for p in side_i:
    for q in side_j:
        if (p, q) != ('ta', 'tc'): nonmatch(p, q)
for p in ['w', 'v']:
    nonmatch(p, 'ta'); nonmatch(p, 'tc')
nonmatch('w', 'v')
for p in cloud:
    for q in side_i + side_j + ['w', 'v'] + cloud:
        if p != q: nonmatch(p, q)
pi = D.switch(['tc', 'y0', 'y1', 'y2'])
core = [('w', 'v'), ('tw', 'tv')]
for sl, o1, o2 in (('al', 'be', 'ga'), ('be', 'al', 'ga')):
    y = f'q{sl}'
    for u, wd in ((y, y + "'"), (y + "'", y)):
        rho = D.perm(swaps=core + [('z', wd), (f'q{o1}', f'q{o2}'), (f"q{o1}'", f"q{o2}'")])
        D.hole(u, D.comp(rho, pi))
D.edge('z', 'w', 1); D.edge('z', 'v', 0)
D.search(seeds, out)
