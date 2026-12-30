#!/usr/bin/env python3
"""Round 84 MARKING, task C (first alternative): the round-57 graph W3 (n = 11) re-read with mlib.
One explicit graph.  Nothing here is a result about the conjecture."""
import os, io, contextlib, runpy
from mlib import TG
HERE = os.path.dirname(os.path.abspath(__file__))
R = os.path.join(HERE, '..', '..', '..',
    'conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__r',
    'r57', 'cardsign', 'witness_w3.py')
with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path(R)
names = ['a', 'u', 'c0', 'c1', 'c2', 'x0', 'y0', 'x1', 'y2', 'x2', 'y1']
tau = [g['tau'][v] for v in range(11)]
T = TG(11, [tuple(e) for e in g['E']], tau, names)
Q = [tuple(sorted(e)) for e in g['Q']]
rk, orb = T.h1()
print(f"W3: n={T.n} edges={len(T.E)} orbits={orb} rank={rk} H1={rk == orb} metric={T.metric()}")
print("  tau:", {names[v]: names[tau[v]] for v in range(11)})
print("  E(MG):", [(names[i], names[j]) for i, j in T.medges], " Q:", [(names[i], names[j]) for i, j in Q],
      " cut:", T.is_cut(Q), " K iso G:", T.iso(Q))
Mdeg = {r: 0 for r in T.reps}
for i, j in T.medges:
    Mdeg[i] += 1; Mdeg[j] += 1
for x in T.blind(Q):
    maps = T.card_maps(Q, x)
    print(f"  blind hole {names[x]} (rep {names[T.rep[x]]}, deg_M = {Mdeg.get(T.rep[x])}): {len(maps)} card map(s)")
    for m in maps:
        print("     map:", {names[v]: names[m[v]] for v in sorted(m)})
        print("     orbitwise:", T.orbitwise(m), " widow fixed:", m[tau[x]] == tau[x],
              " torn pairs (reps):", [names[r] for r in T.torn(m, x)])
