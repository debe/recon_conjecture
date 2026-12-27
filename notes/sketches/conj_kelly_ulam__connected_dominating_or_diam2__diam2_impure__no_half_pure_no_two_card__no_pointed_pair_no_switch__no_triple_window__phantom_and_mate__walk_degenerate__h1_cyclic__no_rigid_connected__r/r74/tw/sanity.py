#!/usr/bin/env python3
"""Round 74 (line TW): sanity profile of the T+ / W3 clauses on the three explicit D2 + H1-cyclic
graphs on record (A = C19^5 - v, W2, W6).  Explicit graphs only, no enumeration of graph classes.
Evidence, not a result.  Reuses the round-44 evaluator (eval_leaf.py; fidelity: r44 report 3-4).

For every Aut(G)-orbit representative (u, v) of ordered pairs it reports
  sep      : the degree-separation hypothesis of T+ (C7) at (u, v)
  |S1|,|S2|: the two sets of C7
  pres     : every automorphism of G - {x, y}, (x, y) in S2, preserves G-degrees
  aut2     : |Aut(G - {u, v})|
and counts
  T+ witnesses            : sep and |S1| < |S2| and pres
  rigid-pair witnesses    : sep and |S1| = 0 and pres          (the residual `RigidPair`)
  2-card orbit control    : pairs with |S1| = 0 (no 2-card copy outside the pointed orbit / mates)
Usage: PYTHONPATH=tools/search python3 sanity.py [A] [W2] [W6]   (from the repository root)
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
RD = os.path.abspath(os.path.join(HERE, '..', '..'))
R44 = os.path.join(RD, '..', os.path.basename(RD).split('__h1_cyclic')[0] + '__no_h1', 'r44_member')
sys.path.insert(0, R44); sys.path.insert(0, RD)
from eval_leaf import Gr, Ctx, aut_group, c_PP, c_TW
import audit_profile as ap


def cand_A():
    n0, k = 19, 5
    V = list(range(1, n0))
    E = [(a - 1, b - 1) for a in V for b in V if a < b and min((a - b) % n0, (b - a) % n0) <= k]
    return Gr(len(V), E, 'A')


ALL = {'A': cand_A, 'W2': ap.ALL['W2'], 'W6': ap.ALL['W6']}


def profile(name):
    G = ALL[name]()
    ctx = Ctx(G)
    print('==', name, 'n', G.n, '|Aut(G)|', ctx.order, flush=True)
    tot = sep_n = tp = rigid = ctl = ctl_sep = 0
    best = None
    for (u, v) in ctx.opair_reps:
        tot += 1
        du, dv = G.deg[u], G.deg[v]
        a = v in G.adj[u]
        sep = (du + 1 != dv and du != dv) if a else (du != dv and du != dv + 1)
        c = ctx.pt[(u, v)]
        S2 = ctx.pt_members[c]
        Rm = {ctx.pt[(y, x)] for (x, y) in S2}
        n1 = sum(1 for (p, q) in ctx.t2_members[ctx.t2[(u, v)]] for pp in ((p, q), (q, p))
                 if ctx.pt[pp] != c and ctx.pt[pp] not in Rm)
        if n1 == 0:
            ctl += 1
        if not sep:
            continue
        sep_n += 1
        if n1 == 0:
            ctl_sep += 1
        pres = all(ctx.presdeg(x, y) for (x, y) in S2)
        if n1 < len(S2) and pres:
            tp += 1
            if n1 == 0:
                rigid += 1
                if best is None:
                    A2 = G.sub([u, v])
                    _, o2 = aut_group(A2, [list(A2)])
                    best = (u, v, n1, len(S2), o2)
    print('   ordered-pair orbit reps:', tot, ' degree-separated:', sep_n)
    print('   reps with |S1| = 0 (2-card orbit control holds at the pair):', ctl, 'of', tot,
          '; among degree-separated:', ctl_sep, 'of', sep_n)
    print('   T+ witnesses (reps):', tp, ' rigid-pair witnesses (|S1| = 0, pres):', rigid)
    print('   first rigid pair (u, v, |S1|, |S2|, |Aut(G-{u,v})|):', best)
    print('   c_PP:', c_PP(ctx))
    print('   c_TW:', c_TW(ctx), flush=True)


if __name__ == '__main__':
    for nm in (sys.argv[1:] or list(ALL)):
        profile(nm)
