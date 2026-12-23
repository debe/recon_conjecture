#!/usr/bin/env python3
"""r44: build tables.md from the result files (T = leaf conjunct true, F = false, i.e. the
graph lies in that checked sibling class or violates C0, ? = undecided)."""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
COLS = ['C0', 'P', 'GLUE', 'D', 'N', 'PP', 'SW', 'AB', 'TW', 'PH', 'BS4', 'CR1', 'WR', 'H1', 'CYC', 'RC', 'g', 'q', 'p']


def load(fn):
    p = os.path.join(HERE, fn)
    return [json.loads(l) for l in open(p)] if os.path.exists(p) else []


def sym(v):
    return {True: 'T', False: 'F', None: '?'}[v]


def table(rows):
    L = ['| graph | n | Aut | ' + ' | '.join(COLS) + ' | D-noH1 | D-cyc |', '|---|---|---|' + '---|' * len(COLS) + '---|---|']
    for r in sorted(rows, key=lambda r: (r['n'], r['name'])):
        res = r['res']
        L.append(f"| {r['name']} | {r['n']} | {res.get('_aut', '')} | " +
                 ' | '.join(sym(res[c][0]) if c in res else '·' for c in COLS) +
                 f" | {r['verdict']['D-noH1']} | {r['verdict']['D-cyc']} |")
    return '\n'.join(L)


def main():
    b1 = load('results.jsonl')
    big = {r['name']: r for r in load('results_big.jsonl')}
    b1 = [big.get(r['name'], r) for r in b1]
    ex = load('results_extra.jsonl')
    b2 = load('results_batch2.jsonl')
    b3 = load('results_batch3.jsonl')
    d2 = load('results_d2h1.jsonl')
    wr = {r['name']: r['WR'] for r in load('results_wr.jsonl')}
    from eval_leaf import verdict
    for r in b3:
        if r['name'] in wr and 'WR' in r['res']:
            r['res']['WR'] = wr[r['name']]
            r['verdict'], r['fail'], r['unk'] = verdict(r['res'])
    out = []
    out.append('## Table 1: requested graphs and controls\n\n' + table(b1) + '\n')
    out.append('## Table 2: powers of cycles\n\n' + table(ex) + '\n')
    c0 = [r for r in b2 if r['res']['C0'][0]]
    out.append('## Table 3: second batch, graphs satisfying C0\n\n' + table(c0) + '\n')
    out.append('Second batch, C0 false (diameter of G or of the complement above 2, or disconnected; no other conjunct evaluated): '
               + '; '.join(sorted(r['name'] for r in b2 if not r['res']['C0'][0])) + '\n')
    c03 = [r for r in b3 if r['res']['C0'][0]]
    out.append('## Table 4: GRR of odd-order Frobenius groups minus a vertex, graphs satisfying C0\n\n' + table(c03) + '\n')
    out.append('Table 4 family, C0 false: ' + '; '.join(sorted(r['name'] for r in b3 if not r['res']['C0'][0])) + '\n')
    out.append('## Table 5: cycle powers minus a vertex in the plain class D2H1 (C0 and an integral-H1 involution)\n\n' + table(d2) + '\n')
    open(os.path.join(HERE, 'tables.md'), 'w').write('\n'.join(out))
    allr = b1 + ex + b2 + b3 + d2
    full = [r for r in allr if len(r['res']) > 2]
    c0all = [r for r in full if r['res']['C0'][0]]
    print('graphs', len(allr), 'fully evaluated', len(full), 'C0 true', len(c0all))
    for c in COLS[1:14]:
        vals = [r['res'][c][0] for r in c0all]
        print(c, 'T', vals.count(True), 'F', vals.count(False), '?', vals.count(None))
    print('members:', [r['name'] for r in allr if 'MEMBER' in r['verdict'].values()])
    print('undecided:', [r['name'] for r in allr if 'undecided' in r['verdict'].values()])
    print('closest:')
    for r in sorted(c0all, key=lambda r: (len(r['fail']), len(r['unk'])))[:12]:
        print('  ', r['name'], r['n'], 'fail', r['fail'], 'unk', r['unk'], 'g6', (r.get('g6') or '') if r['n'] <= 25 else '')
    print('H1 exists:', [(r['name'], r['res']['C0'][0], r['fail']) for r in full if r['res']['H1'][0]])
    # witness shapes
    tw0 = sum(1 for r in c0all if r['res']['TW'][0] is False and '|T1|=0' in r['res']['TW'][1])
    twf = sum(1 for r in c0all if r['res']['TW'][0] is False)
    ph0 = sum(1 for r in c0all if r['res']['PH'][0] is False and 'among 0 H1' in r['res']['PH'][1])
    phf = sum(1 for r in c0all if r['res']['PH'][0] is False)
    print('TW in class', twf, 'with |T1|=0:', tw0, '| PH in class', phf, 'with 0 candidates:', ph0)
    print('PH nonzero cand:', [(r['name'], r['res']['PH'][1]) for r in c0all if r['res']['PH'][0] is False and 'among 0 H1' not in r['res']['PH'][1]][:12])
    print('TW nonzero:', [(r['name'], r['res']['TW'][1]) for r in c0all if r['res']['TW'][0] is False and '|T1|=0' not in r['res']['TW'][1]][:12])
    print('SW leaf-true:', [r['name'] for r in c0all if r['res']['SW'][0]])
    print('BS4:', [(r['name'], r['res']['BS4'][1][:60]) for r in c0all if r['res']['BS4'][0]])


if __name__ == '__main__':
    main()
