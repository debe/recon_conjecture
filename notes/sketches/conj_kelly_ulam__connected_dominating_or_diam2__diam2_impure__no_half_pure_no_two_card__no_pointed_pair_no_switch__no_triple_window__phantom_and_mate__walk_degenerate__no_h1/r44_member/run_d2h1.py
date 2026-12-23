#!/usr/bin/env python3
"""r44: full evaluation of the cycle-power graphs C_n^k − v that satisfy C0 and have an
integral-H1 involution (members of the plain class D2H1 found by scan_cycle_powers.py)."""
import json, os, re, multiprocessing as mp
from eval_leaf import evaluate, verdict
import zoo
HERE = os.path.dirname(os.path.abspath(__file__))


def hits():
    out = []
    for line in open(os.path.join(HERE, 'scan_cycle_powers.out')):
        m = re.match(r'C(\d+)\^(\d+) − v C0 True H1 1 ', line)
        if m:
            out.append((int(m.group(1)), int(m.group(2))))
    return out


def work(nk):
    n, k = nk
    S = zoo.circulant(n, range(1, k + 1), f'C{n}^{k}')
    G = S.minus([0], f'C{n}^{k} − v')
    logf = open(os.path.join(HERE, 'run.log'), 'a')
    res = evaluate(G, mates=None, budget=1200, log=lambda s: (logf.write(s + '\n'), logf.flush()))
    v, fail, unk = verdict(res)
    return {'name': G.name, 'n': G.n, 'g6': G.g6(), 'res': res, 'verdict': v, 'fail': fail, 'unk': unk}


if __name__ == '__main__':
    with mp.Pool(14) as pool, open(os.path.join(HERE, 'results_d2h1.jsonl'), 'w') as f:
        for rec in pool.imap_unordered(work, hits()):
            f.write(json.dumps(rec, default=str) + '\n')
            f.flush()
            r = rec['res']
            print(rec['name'], rec['verdict'], 'fail', rec['fail'], 'unk', rec['unk'], '|', {k: r[k][0] for k in ('H1', 'CYC', 'RC', 'g', 'q', 'p') if k in r}, flush=True)
