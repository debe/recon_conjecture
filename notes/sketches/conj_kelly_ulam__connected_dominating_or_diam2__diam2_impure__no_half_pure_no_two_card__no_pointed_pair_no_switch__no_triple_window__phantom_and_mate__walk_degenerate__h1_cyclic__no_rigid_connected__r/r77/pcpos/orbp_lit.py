#!/usr/bin/env python3
"""r77 PCPOS: second evaluation of the STRONG form at one pair per test graph.
`TwoCardDetP G u v` (= `TwoCardOrbP` under H1, compiled `detP_iff_orbP`) is checked literally by the
reviewer's `detP_fail` (r75/rev/rev_check.py): enumeration of EVERY N with |N| = deg u (no triple
enumeration, no canonical forms).  The pair is the first ordered pair (u, v), u of minimum degree,
that evaluator 1 reports as free of profile phantoms.  Evidence only.
Usage (repository root): python3 orbp_lit.py <r75/rev dir> NAME ..."""
import io, contextlib, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, sys.argv[1])
from rev_check import detP_fail
from pcpos_eval import screen, from_g6, KNOWN, half
for name in sys.argv[2:]:
    G = half(int(name[4:])) if name.startswith('half') else from_g6(KNOWN.get(name, name))
    with contextlib.redirect_stdout(io.StringIO()):
        tot, bad = screen(name, G)
    badp = {(u, v) for (u, v, *_) in bad}
    n = G.number_of_nodes()
    u = min(range(n), key=lambda x: (G.degree(x), x))
    v = next(y for y in range(n) if y != u and (u, y) not in badp)
    res = detP_fail(G, u, v)
    print(f'{name}: n={n} pair ({u},{v}) deg u={G.degree(u)}  evaluator 1: no profile phantom;  '
          f'literal detP_fail: {res}  => TwoCardDetP {"holds" if not res else "FAILS"}')
    sys.stdout.flush()
