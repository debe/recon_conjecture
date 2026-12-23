#!/usr/bin/env python3
"""r44: evaluate every conjunct of both leaves on the named graphs of zoo.py.
Usage: python3 run_all.py [substring filters...]   -> results.jsonl, run.log"""
import sys, json, time, os, multiprocessing as mp
from eval_leaf import evaluate, verdict
import zoo

HERE = os.path.dirname(os.path.abspath(__file__))


def work(args):
    name, big = args
    T = zoo.targets3() if big == 3 else zoo.targets2() if big == 2 else (zoo.big_targets() if big else zoo.targets())
    G = T[name]
    mates = zoo.srg_mates()
    logf = open(os.path.join(HERE, 'run.log'), 'a')

    def log(s):
        logf.write(s + '\n')
        logf.flush()
    skip = ()
    if big in (2, 3):
        from eval_leaf import Ctx, c_C0, Gr
        import eval_leaf
        # batch 2: graphs failing the plain-class conjunct C0 are recorded with C0 only
        class _Lite:
            pass
        lite = _Lite()
        lite.G = G
        ok, det = c_C0(lite)
        if not ok:
            logf.write(f'DONE {name}: C0 fails ({det})\n')
            return {'name': name, 'n': G.n, 'g6': None, 'res': {'C0': (False, det)}, 'verdict': {'D-noH1': 'no', 'D-cyc': 'no'}, 'fail': ['C0'], 'unk': []}
    try:
        res = evaluate(G, mates=mates, skip=skip, budget=1500, log=log)
        v, fail, unk = verdict(res)
        rec = {'name': name, 'n': G.n, 'g6': G.g6() if G.n <= 62 else None, 'res': res, 'verdict': v, 'fail': fail, 'unk': unk}
    except Exception as e:
        import traceback
        rec = {'name': name, 'n': G.n, 'error': traceback.format_exc()}
    log(f'DONE {name}: {rec.get("verdict")} fail={rec.get("fail")} unk={rec.get("unk")} err={rec.get("error")}')
    return rec


if __name__ == '__main__':
    filt = sys.argv[1:]
    names = [(n, False) for n in zoo.targets()] + [(n, True) for n in zoo.big_targets()]
    if filt and filt[0] == '--batch3':
        names = [(n, 3) for n in zoo.targets3()]
        filt = ['3']
    if filt and filt[0] == '--batch2':
        names = [(n, 2) for n in zoo.targets2()]
        filt = ['']
    if filt:
        names = [x for x in names if filt in ([''], ['3']) or any(f in x[0] for f in filt)]
    out = os.path.join(HERE, ('results_batch3.jsonl' if filt == ['3'] else 'results_batch2.jsonl' if filt == [''] else 'results_big.jsonl') if filt else 'results.jsonl')
    with mp.Pool(14, maxtasksperchild=1) as pool, open(out, 'a') as f:
        for rec in pool.imap_unordered(work, names):
            f.write(json.dumps(rec, default=str) + '\n')
            f.flush()
            print(rec['name'], rec.get('verdict'), 'fail', rec.get('fail'), 'unk', rec.get('unk'), rec.get('error', ''), flush=True)
