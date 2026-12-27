#!/usr/bin/env python3
"""Round 74 (line TW): full clause profile of the explicit graph hz(4, 8) (chain.py), reusing the
round-73 profiler `r73/leaf/cand.py::run` (r44 evaluate, r52 review_witness, r57 WD/WF analysis).
Explicit graph only.  Evidence, not a result.
Usage (repository root): PYTHONPATH=tools/search python3 profile_hz.py [m seed]
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
RD = os.path.abspath(os.path.join(HERE, '..', '..'))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(RD, 'r73', 'leaf'))
args = sys.argv[1:]
sys.argv = sys.argv[:1]
import chain, cand
from eval_leaf import Ctx, h1_involutions

if __name__ == '__main__':
    m, seed = (int(args[0]), int(args[1])) if len(args) >= 2 else (4, 8)
    G = chain.hz(m, seed)
    taus, note = h1_involutions(Ctx(G))
    tau = [taus[0][v] for v in G.V]
    cand.run(G.name, G.n, G.edges(), tau)
