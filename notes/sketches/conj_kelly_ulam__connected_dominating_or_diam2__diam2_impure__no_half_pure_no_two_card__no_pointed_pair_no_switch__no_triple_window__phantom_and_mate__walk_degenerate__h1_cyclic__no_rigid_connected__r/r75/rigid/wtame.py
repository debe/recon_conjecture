#!/usr/bin/env python3
"""Round 75 (line RIGID): does the typed sufficient condition `WTame` of r75_rigid.lean hold at
some pair of the explicit graphs?
  WTame G u v : every isomorphism e : G - {p1, p2} -> G - {u, v} with deg p1 in the W3 degree
                window of (u, v) carries N(p2) - p1 onto N(u) - v.
All isomorphisms G - {p1, p2} -> M = G - {u, v} are g o e0 with g in Aut(M), so the test is:
generators of Aut(M) preserve N(u) - v, and one isomorphism per window copy carries N(p2) - p1
onto N(u) - v.  Also printed: W3 (round-44 evaluator), the r74 RigidTriple count and the
TameTriple count (twin4.weak_rigid_triple).
Graphs: A = C19^5 - v, W2, W6, K10, half(6), halfz(5), hz(4, 8), TW4 = twin4.build(4, 4, 1, 46).
Explicit graphs only.  Evidence about candidate Props, not a result.
Usage (repository root): PYTHONPATH=tools/search python3 wtame.py [names]
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
RD = os.path.abspath(os.path.join(HERE, '..', '..'))
R44 = os.path.join(RD, '..', os.path.basename(RD).split('__h1_cyclic')[0] + '__no_h1', 'r44_member')
sys.path.insert(0, R44); sys.path.insert(0, RD); sys.path.insert(0, os.path.join(RD, 'r74', 'tw'))
sys.path.insert(0, HERE)
from eval_leaf import Gr, Ctx, aut_group, find_iso, c_TW, c_C0, h1_involutions, tau_acyclic
import audit_profile as ap
import sanity, klein, chain, twin4


def k10():
    n, E, tau, pi, _ = klein.build(3, 10)
    return Gr(n, E, 'K10')


def tw4():
    n, E, tau = twin4.build(4, 4, 1, 46)
    return Gr(n, E, 'TW4')


ALL = {'A': sanity.cand_A, 'W2': ap.ALL['W2'], 'W6': ap.ALL['W6'], 'K10': k10,
       'half6': lambda: chain.half(6), 'halfz5': lambda: chain.halfz(5),
       'hz4_8': lambda: chain.hz(4, 8), 'TW4': tw4}


def window(G, u, v, p1):
    d1, dv = G.deg[p1], G.deg[v]
    if v in G.adj[u]:
        return d1 + 1 == dv or d1 == dv
    return d1 == dv or d1 == dv + 1


def wtame(ctx, u, v):
    """(verdict, reason)."""
    G = ctx.G
    M = G.sub([u, v])
    Nu = G.adj[u] - {v}
    gens, order = aut_group(M, [list(M)])
    if any(frozenset(g[t] for t in Nu) != Nu for g in gens):
        return False, 'aut'
    for (p, q) in ctx.t2_members[ctx.t2[(u, v)]]:
        for (p1, p2) in ((p, q), (q, p)):
            if not window(G, u, v, p1):
                continue
            Mp = G.sub([p1, p2])
            e0 = find_iso(Mp, [list(Mp)], M, [list(M)])
            assert e0 is not None
            if frozenset(e0[t] for t in G.adj[p2] - {p1}) != Nu:
                return False, 'copy(%d,%d)' % (p1, p2)
    return True, '|Aut(M)|=%d' % order


if __name__ == '__main__':
    for nm in (sys.argv[1:] or list(ALL)):
        G = ALL[nm]()
        ctx = Ctx(G)
        taus, note = h1_involutions(ctx)
        cyc = [not tau_acyclic(G, t) for t in (taus or [])]
        print('==', nm, 'n', G.n, '|Aut(G)|', ctx.order, ' D2:', c_C0(ctx), ' H1:', note,
              ' cyclic MG:', cyc, flush=True)
        good, why = [], {}
        for (u, v) in ctx.opair_reps:
            ok, r = wtame(ctx, u, v)
            if ok:
                good.append((u, v, r))
            else:
                k = r if r == 'aut' else 'copy'
                why[k] = why.get(k, 0) + 1
        print('   ordered pair reps', len(ctx.opair_reps), ' WTame reps', len(good),
              ' first', good[:3], ' failures', why, flush=True)
        if len(sys.argv) > 1 and os.environ.get('WT_FULL'):
            print('   W3 :', c_TW(ctx), flush=True)
            print('   (triple reps, TameTriple reps, first, RigidTriple reps):',
                  twin4.weak_rigid_triple(ctx), flush=True)
