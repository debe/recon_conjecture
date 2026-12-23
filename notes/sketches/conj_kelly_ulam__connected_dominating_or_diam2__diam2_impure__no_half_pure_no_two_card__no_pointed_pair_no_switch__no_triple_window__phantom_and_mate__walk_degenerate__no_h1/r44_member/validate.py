#!/usr/bin/env python3
"""r44: compare eval_leaf.py with the brute-force transcription literal.py on small named
graphs (n = 5, 6), and compare P, D, N with the round-43 referee's independent script."""
import sys, json, time, os, multiprocessing as mp
import eval_leaf as E
import literal as Lt

SMALL = {
    'C5': (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]),
    'P5': (5, [(0, 1), (1, 2), (2, 3), (3, 4)]),
    'bull': (5, [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4)]),
    'house': (5, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 4)]),
    'gem': (5, [(0, 1), (1, 2), (2, 3), (4, 0), (4, 1), (4, 2), (4, 3)]),
    'kite': (5, [(0, 1), (1, 2), (2, 0), (2, 3), (1, 3), (3, 4)]),
    'banner': (5, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4)]),
    'chair': (5, [(0, 1), (1, 2), (2, 3), (1, 4)]),
    'cricket': (5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2)]),
    'dart': (5, [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (0, 4)]),
    'butterfly': (5, [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)]),
    'P4+K1': (5, [(0, 1), (1, 2), (2, 3)]),
    'K2,3': (5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]),
    'P4': (4, [(0, 1), (1, 2), (2, 3)]),
    'paw': (4, [(0, 1), (1, 2), (2, 0), (2, 3)]),
    'C6': (6, [(i, (i + 1) % 6) for i in range(6)]),
    'prism': (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]),
    'net': (6, [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4), (2, 5)]),
    'P6': (6, [(i, i + 1) for i in range(5)]),
    'asym6': (6, [(0, 1), (1, 2), (2, 3), (3, 4), (1, 3), (3, 5), (4, 5)][:6] + [(2, 5)]),
    'domino': (6, [(0, 1), (1, 2), (3, 4), (4, 5), (0, 3), (1, 4), (2, 5)]),
    'antenna': (6, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 4), (4, 5)]),
    'A-graph': (6, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 5)]),
}

SMALL.update({
    'K5': (5, [(a, b) for a in range(5) for b in range(a + 1, 5)]),
    'K1,4': (5, [(0, i) for i in range(1, 5)]),
    'C4+K1': (5, [(0, 1), (1, 2), (2, 3), (3, 0)]),
    'P3+K2': (5, [(0, 1), (1, 2), (3, 4)]),
    'K3+K2': (5, [(0, 1), (1, 2), (2, 0), (3, 4)]),
    'W4': (5, [(0, 1), (1, 2), (2, 3), (3, 0), (4, 0), (4, 1), (4, 2), (4, 3)]),
    'K3,3': (6, [(i, 3 + j) for i in range(3) for j in range(3)]),
    'K3,3-e': (6, [(i, 3 + j) for i in range(3) for j in range(3)][1:]),
    '3K2': (6, [(0, 1), (2, 3), (4, 5)]),
    '2K3': (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]),
    '2P3': (6, [(0, 1), (1, 2), (3, 4), (4, 5)]),
    'octahedron': (6, [(a, b) for a in range(6) for b in range(a + 1, 6) if b - a != 3]),
    'co-domino': (6, [(a, b) for a in range(6) for b in range(a + 1, 6) if (a, b) not in [(0, 1), (1, 2), (3, 4), (4, 5), (0, 3), (1, 4), (2, 5)]]),
    'co-P6': (6, [(a, b) for a in range(6) for b in range(a + 1, 6) if b - a != 1]),
    'fish': (6, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (0, 5), (4, 5)]),
    'cross': (6, [(0, 1), (0, 2), (0, 3), (0, 4), (4, 5)]),
    'H-graph': (6, [(0, 1), (1, 2), (1, 3), (3, 4), (3, 5)]),
    'R-graph': (6, [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (0, 5)]),
    '5-pan': (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5)]),
    'C5+K1': (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]),
    'W5': (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)] + [(5, i) for i in range(5)]),
})

HERE = os.path.dirname(os.path.abspath(__file__))


def work(name):
    n, edges = SMALL[name]
    G = E.Gr(n, edges, name)
    ctx = E.Ctx(G)
    LG = Lt.L(n, edges)
    fast = {'C0': E.c_C0(ctx)[0], 'P': E.c_P(ctx)[0], 'GLUE': E.c_GLUE(ctx)[0], 'D': E.c_D(ctx)[0], 'N': E.c_N(ctx)[0],
            'PP': E.c_PP(ctx)[0], 'SW': E.c_SW(ctx)[0], 'AB': E.c_AB(ctx)[0], 'TW': E.c_TW(ctx)[0],
            'PH': E.c_PH(ctx)[0], 'BS4': E.c_BS4(ctx, None, exhaustive_limit=15)[0], 'CR1': E.c_CR1(ctx)[0], 'WR': E.c_WR(ctx)[0]}
    lit = {'C0': Lt.lit_C0(LG)}
    for k, f in Lt.ALL.items():
        lit[k] = f(LG)
    taus, _ = E.h1_involutions(ctx)
    ft = sorted(tuple(t[v] for v in G.V) for t in taus)
    lt = sorted(Lt.lit_H1_taus(LG))
    tau_cmp = []
    for t in lt:
        tau = {v: t[v] for v in G.V}
        lres = Lt.lit_tau(LG, t)
        F = [v for v in G.V if tau[v] == v]
        P = [v for v in G.V if tau[v] != v]
        rigid = E.tau_pair_rigid(G, tau)
        two = len(F) >= 2
        ex = E.tau_exotic(G, tau)
        fres = {'acyclic': E.tau_acyclic(G, tau), 'rigid': rigid, 'cut': E.tau_cut_connected(G, tau),
                'RC': rigid and E.tau_cut_connected(G, tau) and len(F) <= len(P) and two,
                'exotic': ex, 'g': rigid and two and not ex,
                'q': any(E.tau_quotient_rigid_at(G, tau, x) for x in F), 'p': E.tau_pinned(G, tau, ctx)}
        tau_cmp.append((t, fres, lres, fres == lres))
    return {'name': name, 'n': n, 'fast': fast, 'lit': lit, 'agree': fast == lit, 'h1_fast': ft, 'h1_lit': lt,
            'h1_agree': ft == lt, 'tau': tau_cmp}


if __name__ == '__main__':
    names = sys.argv[1:] or list(SMALL)
    bad = 0
    with mp.Pool(14) as pool, open(os.path.join(HERE, 'validate.jsonl'), 'w') as f:
        for r in pool.imap_unordered(work, names):
            f.write(json.dumps(r, default=str) + '\n')
            f.flush()
            diff = {k: (r['fast'][k], r['lit'][k]) for k in r['fast'] if r['fast'][k] != r['lit'][k]}
            tb = [x for x in r['tau'] if not x[3]]
            bad += bool(diff) + (not r['h1_agree']) + len(tb)
            inclass = ''.join(k + ' ' for k in r['lit'] if r['lit'][k])
            print(f"{r['name']:10s} n={r['n']} agree={r['agree']} h1_agree={r['h1_agree']} #tau={len(r['h1_lit'])} tau_agree={not tb} in: {inclass} diff={diff} {tb if tb else ''}", flush=True)
    print('MISMATCHES', bad)
