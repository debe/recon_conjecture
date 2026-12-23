#!/usr/bin/env python3
"""r44: second validation layer.
(a) n = 7: Andrasfai(3) − v (has an integral-H1 involution with a cyclic matching graph):
    literal.py against eval_leaf.py on every conjunct except PH (2^21 graphs K), and on the
    per-τ D-cyc clauses.
(b) the strongly-regular shortcut of c_BS4 (paper lemma) against the exhaustive literal
    answer on small strongly regular graphs and their vertex-deleted graphs."""
import sys, time
import eval_leaf as E
import literal as Lt
import zoo


def cmp7(G):
    edges = G.edges()
    ctx = E.Ctx(G)
    LG = Lt.L(G.n, edges)
    fast = {'C0': E.c_C0(ctx)[0], 'P': E.c_P(ctx)[0], 'GLUE': E.c_GLUE(ctx)[0], 'D': E.c_D(ctx)[0], 'N': E.c_N(ctx)[0],
            'PP': E.c_PP(ctx)[0], 'SW': E.c_SW(ctx)[0], 'AB': E.c_AB(ctx)[0], 'TW': E.c_TW(ctx)[0],
            'BS4': E.c_BS4(ctx, None, exhaustive_limit=16)[0], 'CR1': E.c_CR1(ctx)[0], 'WR': E.c_WR(ctx)[0]}
    lit = {'C0': Lt.lit_C0(LG)}
    for k, f in Lt.ALL.items():
        if k == 'PH':
            continue
        t = time.time()
        lit[k] = f(LG)
        print(f'   literal {k}: {lit[k]} ({time.time() - t:.1f}s)', flush=True)
    print(G.name, 'fast', fast)
    print(G.name, 'lit ', lit)
    print(G.name, 'AGREE' if fast == lit else 'MISMATCH', {k: (fast[k], lit[k]) for k in fast if fast[k] != lit[k]})
    taus, _ = E.h1_involutions(ctx)
    ft = sorted(tuple(t[v] for v in G.V) for t in taus)
    lt = sorted(Lt.lit_H1_taus(LG))
    print(G.name, 'H1 involutions fast', ft, 'literal', lt, 'AGREE' if ft == lt else 'MISMATCH')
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
        print(G.name, 'tau', t, 'fast', fres, 'lit', lres, 'AGREE' if fres == lres else 'MISMATCH')


def lemma_vs_exhaustive():
    oct_ = zoo.Gr(6, [(a, b) for a in range(6) for b in range(a + 1, 6) if b - a != 3], 'octahedron')
    for S in (zoo.cycle(5), zoo.k33(), oct_):
        par = E.srg_params(S.adj)
        mates = {par: [S]}
        for G in (S, S.minus([0], S.name + ' − v')):
            ctx = E.Ctx(G)
            lem = E.c_BS4(ctx, mates, exhaustive_limit=0)
            lit = Lt.lit_BS4(Lt.L(G.n, G.edges()))
            print('BS4 lemma path', G.name, lem, '| literal exhaustive:', lit, 'AGREE' if lem[0] == lit else 'MISMATCH')


if __name__ == '__main__':
    lemma_vs_exhaustive()
    A = zoo.andrasfai(3)
    cmp7(A.minus([0], 'Andrasfai(3) − v'))
