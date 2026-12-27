#!/usr/bin/env python3
"""Round 74 (line TW): do the two typed residuals of r74_tw.lean hold on the explicit graphs?
  RigidPair   : exists a degree-separated (u, v) with Aut(G - {u, v}) trivial and S1 = empty
  RigidTriple : exists distinct (u, v, w) with trivial stabiliser of w in Aut(G - {u, v}) and
                T1 = empty
Graphs: A = C19^5 - v, W2, W6 (round 73 table), K10 (klein.py seed 10), half(6), halfz(5)
(chain.py).  Explicit graphs only.  Evidence about candidate Props, not a result.
Usage (repository root): PYTHONPATH=tools/search python3 residual.py [names]
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
RD = os.path.abspath(os.path.join(HERE, '..', '..'))
R44 = os.path.join(RD, '..', os.path.basename(RD).split('__h1_cyclic')[0] + '__no_h1', 'r44_member')
sys.path.insert(0, R44); sys.path.insert(0, RD); sys.path.insert(0, HERE)
from eval_leaf import Gr, Ctx, aut_group, c_PP, c_TW
import audit_profile as ap
import sanity, klein, chain


def k10():
    n, E, tau, pi, _ = klein.build(3, 10)
    return Gr(n, E, 'K10')


ALL = {'A': sanity.cand_A, 'W2': ap.ALL['W2'], 'W6': ap.ALL['W6'], 'K10': k10,
       'half6': lambda: chain.half(6), 'halfz5': lambda: chain.halfz(5)}


def rigid_pair(ctx):
    G = ctx.G
    cnt, first, sep_n = 0, None, 0
    for (u, v) in ctx.opair_reps:
        du, dv = G.deg[u], G.deg[v]
        a = v in G.adj[u]
        sep = (du + 1 != dv and du != dv) if a else (du != dv and du != dv + 1)
        if not sep:
            continue
        sep_n += 1
        c = ctx.pt[(u, v)]
        S2 = ctx.pt_members[c]
        Rm = {ctx.pt[(y, x)] for (x, y) in S2}
        n1 = sum(1 for (p, q) in ctx.t2_members[ctx.t2[(u, v)]] for pp in ((p, q), (q, p))
                 if ctx.pt[pp] != c and ctx.pt[pp] not in Rm)
        if n1:
            continue
        A2 = G.sub([u, v])
        _, o2 = aut_group(A2, [list(A2)])
        if o2 == 1:
            cnt += 1
            first = first or (u, v)
    return sep_n, cnt, first


def rigid_triple(ctx):
    G = ctx.G
    rep, tt1, tt2, m1, m2 = ctx.triples()
    reps = sorted(set(rep.values()))
    cnt, first = 0, None
    for r in reps:
        u, v, w = r
        T2m = m2[tt2[r]]
        Rm = {tt2[(y, x, z)] for (x, y, z) in T2m}
        a = v in G.adj[u]
        dv = G.deg[v]
        t1 = 0
        for p in m1[tt1[r]]:
            d1 = G.deg[p[0]]
            if a and not (d1 + 1 == dv or d1 == dv):
                continue
            if (not a) and not (d1 == dv or d1 == dv + 1):
                continue
            if tt2[p] in Rm:
                continue
            t1 += 1
        if t1:
            continue
        A2 = G.sub([u, v])
        _, o = aut_group(A2, [[w], [t for t in A2 if t != w]])
        if o == 1:
            cnt += 1
            first = first or r
    return len(reps), cnt, first


if __name__ == '__main__':
    for nm in (sys.argv[1:] or list(ALL)):
        G = ALL[nm]()
        ctx = Ctx(G)
        print('==', nm, 'n', G.n, '|Aut(G)|', ctx.order, flush=True)
        print('   T+ :', c_PP(ctx))
        print('   RigidPair   (degree-separated reps, rigid reps, first):', rigid_pair(ctx), flush=True)
        print('   W3 :', c_TW(ctx))
        print('   RigidTriple (triple reps, rigid reps, first):', rigid_triple(ctx), flush=True)
