#!/usr/bin/env python3
"""r44: extra named family with integral-H1 involutions: powers of cycles C_n^k minus a
vertex (circulants C_n(1..k); Aut = dihedral, vertex stabiliser of order 2)."""
import json, os, multiprocessing as mp
from eval_leaf import evaluate, verdict
import zoo
HERE = os.path.dirname(os.path.abspath(__file__))
PAIRS = [(9, 2), (10, 2), (11, 3), (12, 3), (13, 3), (13, 4), (14, 4), (15, 4), (16, 5), (17, 5), (18, 5), (19, 6)]


def work(nk):
    n, k = nk
    S = zoo.circulant(n, range(1, k + 1), f'C{n}^{k}')
    out = []
    for G in (S, S.minus([0], f'C{n}^{k} − v')):
        res = evaluate(G, mates=None, budget=600)
        v, fail, unk = verdict(res)
        out.append({'name': G.name, 'n': G.n, 'g6': G.g6(), 'res': res, 'verdict': v, 'fail': fail, 'unk': unk})
    return out


if __name__ == '__main__':
    with mp.Pool(12) as pool, open(os.path.join(HERE, 'results_extra.jsonl'), 'w') as f:
        for recs in pool.imap_unordered(work, PAIRS):
            for rec in recs:
                f.write(json.dumps(rec, default=str) + '\n')
                r = rec['res']
                print(rec['name'], rec['verdict'], 'fail', rec['fail'], 'unk', rec['unk'], '| H1', r['H1'][1], {k: r[k][0] for k in ('CYC', 'RC', 'g', 'q', 'p') if k in r}, flush=True)
