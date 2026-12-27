#!/usr/bin/env python3
"""Round 74 (line TW): cross-check of the fast evaluators c_PP (T+) and c_TW (W3) against the
round-44 brute-force transcription (literal.py: all bijections for every isomorphism test) on the
half graphs half(3), half(4) (n = 6, 8).  The fast evaluator is what classifies half(6) and
hz(4, 8); this checks the same family at a size where the literal version terminates.
Evidence only.  Usage (repository root): PYTHONPATH=tools/search python3 literal_check.py
"""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import chain
from eval_leaf import Ctx, c_PP, c_TW
import literal as Lt

if __name__ == '__main__':
    for m in (3, 4):
        G = chain.half(m)
        ctx = Ctx(G)
        t0 = time.time()
        L = Lt.L(G.n, G.edges())
        lp = Lt.lit_PP(L)
        print('half(%d) n=%d  T+: fast %s literal %s  (%.1fs)' % (m, G.n, c_PP(ctx)[0], lp, time.time() - t0), flush=True)
        if m == 3:
            t0 = time.time()
            lt = Lt.lit_TW(L)
            print('          W3: fast %s literal %s  (%.1fs)' % (c_TW(ctx)[0], lt, time.time() - t0), flush=True)
