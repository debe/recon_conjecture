#!/usr/bin/env python3
"""Round 88 MOSTBLIND, design TC: twin clouds on the K_{2,4} core (mechanism M2; `single` = M1 variant).

Core (ties hold): hubs A, B; routes R1..R4; A-Ri all +, Ri-B sign + for i = 1, 3 and - for i = 2, 4.
Q = {A R1, A R2}.  The transpositions (R1 R2) and (R3 R4) of the quotient carry [Q].
Cloud c (c = 1, 2) on the swap pair (R, S) = (R_{2c-1}, R_{2c}): slots 0, al, be, ga = al + be of Z2^2;
slot 0 holds one tau-fixed vertex x, the other slots hold twin pairs (M-isolated).  Slots 0, ga are joined
to R, slots al, be to S.  The translations by al and be, with R <-> S, are symmetries of the unsigned parent
(all slots full) that carry the twist; ga does not.  Designed blind holes: the twins of slots al, be.
With `single` every slot holds one fixed vertex and slot 0 is empty (M1): blind = slots al, be.
usage: tc.py [seeds=400] [out] [single]"""
import sys
from mb import Design
seeds = int(sys.argv[1]) if len(sys.argv) > 1 else 400
out = sys.argv[2] if len(sys.argv) > 2 else None
single = 'single' in sys.argv
pairs = [('a', "a'"), ('b', "b'")] + [(f'r{i}', f"r{i}'") for i in range(1, 5)]
fixed = []
for c in (1, 2):
    for sl in ('al', 'be', 'ga'):
        if single: fixed.append(f'y{c}{sl}')
        else: pairs.append((f'y{c}{sl}', f"y{c}{sl}'"))
    if not single: fixed.append(f'x{c}')
names = [v for p in pairs for v in p] + fixed
D = Design(names, pairs, Q=[('a', 'r1'), ('a', 'r2')])
for i in range(1, 5):
    D.matching('a', f'r{i}')
    D.matching(f'r{i}', 'b' if i % 2 else "b'")
D.close_nonmatching()
for c in (1, 2):
    R, S = f'r{2 * c - 1}', f'r{2 * c}'
    X = [R, S] if c == 1 else ['r1', 'r2', 'b']          # Q + delta(X) = the blocks R-B, S-B
    pi = D.switch(X)
    core = [(R, S), (R + "'", S + "'")]
    for sl, o1, o2 in (('al', 'be', 'ga'), ('be', 'al', 'ga')):
        y = f'y{c}{sl}'
        if single:
            rho = D.perm(swaps=core + [(f'y{c}{o1}', f'y{c}{o2}')])
            D.hole(y, D.comp(rho, pi))
        else:
            for u, w in ((y, y + "'"), (y + "'", y)):
                rho = D.perm(swaps=core + [(f'x{c}', w), (f'y{c}{o1}', f'y{c}{o2}'), (f"y{c}{o1}'", f"y{c}{o2}'")])
                D.hole(u, D.comp(rho, pi))
    if single:
        D.edge(f'y{c}ga', R, 1); D.edge(f'y{c}ga', S, 0)
    else:
        D.edge(f'x{c}', R, 1); D.edge(f'x{c}', S, 0)
D.search(seeds, out)
