#!/usr/bin/env python3
"""Round 88 MOSTBLIND, design TRI5: three consecutive blind pairs i - j - z on a Q-odd 5-cycle
i - j - z - y - x - i of the matching graph (mechanism M3 three times; A4 on the block of i).

Pairs i = {ta, a}, j = {tc, c}, z = {td, d}; Q = {i j}; deg_M(j) = 2, so {i j} + {j z} = delta({j}).
Card maps (all of order 3, inverted by tau):
  phi (hole ta):  (tc c f)(td d g), y-lines (ty0 y0 n0)(ty2 y1 n1)(ty1 y2 n2), x spread (x0 x1 x2)(tx0 tx1 tx2)
  psi (hole tc):  (ta a fp), y spread (y0 y1 y2)(ty0 ty1 ty2), x-lines (tx0 x0 p0)(tx2 x1 p1)(tx1 x2 p2)
  chi (hole td, for the twist moved to j z):  (tc c f)(ta a m), y spread as psi, x-lines with mates q0 q1 q2
Type table (H hole pair, L line with mate, S spread, F fixed):
  i: H L L   j: L H L   z: L F H   y: L S S   x: S L L      (columns phi, psi, chi)
usage: tri5.py [extra=2] [seeds=600] [out] [options: chiinv]"""
import sys
from mb import Design
extra = int(sys.argv[1]) if len(sys.argv) > 1 else 2
seeds = int(sys.argv[2]) if len(sys.argv) > 2 else 600
out = sys.argv[3] if len(sys.argv) > 3 and not sys.argv[3].startswith('opt') else None
pairs = [('ta', 'a'), ('tc', 'c'), ('td', 'd')]
pairs += [(f'y{k}', f'ty{(-k) % 3}') for k in range(3)] + [(f'x{k}', f'tx{(-k) % 3}') for k in range(3)]
fixed = ['fp', 'm', 'f', 'g'] + [f'n{k}' for k in range(3)] + [f'p{k}' for k in range(3)] + [f'q{k}' for k in range(3)]
fixed += [f'e{k}' for k in range(extra)]
names = [v for p in pairs for v in p] + fixed
D = Design(names, pairs, Q=[('a', 'c')])
ysp = [('y0', 'y1', 'y2'), ('ty0', 'ty1', 'ty2')]
if 'chiinv' in sys.argv: ysp2 = [('y0', 'y2', 'y1'), ('ty0', 'ty2', 'ty1')]
else: ysp2 = ysp
phi = D.perm(cycles=[('tc', 'c', 'f'), ('td', 'd', 'g'), ('ty0', 'y0', 'n0'), ('ty2', 'y1', 'n1'), ('ty1', 'y2', 'n2'),
                     ('x0', 'x1', 'x2'), ('tx0', 'tx1', 'tx2')])
psi = D.perm(cycles=[('ta', 'a', 'fp')] + ysp + [('tx0', 'x0', 'p0'), ('tx2', 'x1', 'p1'), ('tx1', 'x2', 'p2')])
chi = D.perm(cycles=[('tc', 'c', 'f'), ('ta', 'a', 'm')] + ysp2 + [('tx0', 'x0', 'q0'), ('tx2', 'x1', 'q1'), ('tx1', 'x2', 'q2')])
for g in (phi, psi, chi):
    assert all(D.tau[g[D.tau[g[v]]]] == v for v in range(D.n)), 'tau does not invert'
pj = D.switch(['c'])
chiK = D.comp(chi, pj)            # K - td -> G - td, K = twist at i j
D.hole('ta', phi); D.hole('a', D.conj(phi))
D.hole('tc', psi); D.hole('c', D.conj(psi))
D.hole('td', chiK); D.hole('d', D.conj(chiK))
D.matching('a', 'c'); D.matching('c', 'd'); D.matching('d', 'y0'); D.matching('y0', 'x0'); D.matching('a', 'x0')
def nonmatch(p, q):
    i, j = D.ix[p], D.ix[q]; D.S.eq((i, j), (i, D.tau[j]))
for q in ['y0', 'y1', 'y2', 'x0', 'x1', 'x2']: nonmatch('c', q)
nonmatch('a', 'd')
print('after constraints: consistent =', D.S.ok)
D.search(seeds, out)
