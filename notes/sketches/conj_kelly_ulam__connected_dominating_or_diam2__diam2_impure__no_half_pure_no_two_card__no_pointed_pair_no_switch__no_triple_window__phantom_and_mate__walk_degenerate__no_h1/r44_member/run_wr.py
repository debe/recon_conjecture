#!/usr/bin/env python3
"""r44: decide the WR clause for the 38-vertex GRR graphs with a larger exact search."""
import json, os, multiprocessing as mp
import zoo
from eval_leaf import Ctx, c_WR
HERE = os.path.dirname(os.path.abspath(__file__))


def work(name):
    G = zoo.targets3()[name]
    inc, det = c_WR(Ctx(G), mitm_limit=40)
    return {'name': name, 'WR': (None if inc is None else (not inc), det)}


if __name__ == '__main__':
    names = [n for n, G in zoo.targets3().items() if G.n == 38 and ('t=5' in n or 't=6' in n or 't=7' in n or 't=8' in n)]
    with mp.Pool(4) as pool, open(os.path.join(HERE, 'results_wr.jsonl'), 'w') as f:
        for r in pool.imap_unordered(work, names):
            f.write(json.dumps(r) + '\n')
            f.flush()
            print(r, flush=True)
