#!/usr/bin/env python3
"""Round 74 (line TW): ONE explicit witness that the 2-card analogue of `card_iso_orbit` is false
on the positive conjuncts of the leaf (C0, C1, C2 = D2, C15 = integral H1, C16 = cyclic MG).

Construction (broken Klein symmetry).  Let K = {1, tau, pi, tau pi} act on the vertex set with
k regular orbits and two orbits {x, p = pi x}, {y, q = pi y} of tau-fixed points.  Take a random
K-invariant graph F (seeded) and toggle the single tau-fixed pair {x, q}.  Then tau is still an
automorphism of G = F ^ {xq}, pi is not, and pi restricts to an isomorphism
G - {x, y} -> G - {p, q}  (the toggled pair meets both deleted sets).  If G has integral H1 for tau,
then G - x and G - p are NOT isomorphic (`card_iso_orbit`: x, p are tau-fixed and distinct), so
(p, q) is a 2-card copy of (x, y) that is neither of its pointed type nor a mate: it lies in S1.
The script draws seeds until C0 (D2), |Aut G| = 2, integral H1 for tau and a cyclic matching graph
all hold, then verifies the claim with the round-44 evaluator and prints the T+ / W3 status.
Evidence about a candidate lemma, not a result.  Usage (repository root):
  PYTHONPATH=tools/search python3 klein.py [k] [max_seeds]
"""
import itertools, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
RD = os.path.abspath(os.path.join(HERE, '..', '..'))
R44 = os.path.join(RD, '..', os.path.basename(RD).split('__h1_cyclic')[0] + '__no_h1', 'r44_member')
sys.path.insert(0, R44)
from eval_leaf import Gr, Ctx, c_C0, c_PP, c_TW, h1_involutions, tau_acyclic, find_iso


def build(k, seed):
    # vertices: regular orbit i: 4i + {0: a, 1: tau a, 2: pi a, 3: tau pi a}; then x, p, y, q
    n = 4 * k + 4
    x, p, y, q = 4 * k, 4 * k + 1, 4 * k + 2, 4 * k + 3
    tau, pi = list(range(n)), list(range(n))
    for i in range(k):
        b = 4 * i
        tau[b], tau[b + 1], tau[b + 2], tau[b + 3] = b + 1, b, b + 3, b + 2
        pi[b], pi[b + 1], pi[b + 2], pi[b + 3] = b + 2, b + 3, b, b + 1
    pi[x], pi[p], pi[y], pi[q] = p, x, q, y
    rnd = random.Random(seed)
    seen, E = set(), set()
    for a, b in itertools.combinations(range(n), 2):
        e = frozenset((a, b))
        if e in seen:
            continue
        orb = {e, frozenset((tau[a], tau[b])), frozenset((pi[a], pi[b])),
               frozenset((tau[pi[a]], tau[pi[b]]))}
        seen |= orb
        if rnd.random() < 0.5:
            E |= orb
    E ^= {frozenset((x, q))}
    return n, [tuple(sorted(e)) for e in E], tau, pi, (x, y, p, q)


def main():
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    mx = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    for seed in range(mx):
        n, E, tau, pi, (x, y, p, q) = build(k, seed)
        G = Gr(n, E, f'klein{k}_{seed}')
        ctx = Ctx(G)
        if not c_C0(ctx)[0] or ctx.order != 2:
            continue
        taus, note = h1_involutions(ctx)
        if not taus or [taus[0][v] for v in range(n)] != tau:
            continue
        if tau_acyclic(G, tau):
            continue
        print('seed', seed, 'n', n, 'edges', len(E), 'graph6', G.g6())
        print('   C0 (D2):', c_C0(ctx), ' |Aut G| =', ctx.order, ' H1:', note,
              ' matching graph acyclic:', tau_acyclic(G, tau))
        print('   tau =', tau)
        print('   (x, y, p, q) =', (x, y, p, q), ' degrees', [G.deg[t] for t in (x, y, p, q)])
        A1, A2 = G.sub([x, y]), G.sub([p, q])
        iso = find_iso(A1, [list(A1)], A2, [list(A2)])
        print('   G-{x,y} iso G-{p,q}:', iso is not None,
              ' same 2-type in Ctx:', ctx.t2[(x, y)] == ctx.t2[(p, q)])
        print('   card types c1: x', ctx.c1[x], 'p', ctx.c1[p], 'y', ctx.c1[y], 'q', ctx.c1[q],
              ' (G-x iso G-p:', ctx.c1[x] == ctx.c1[p], ')')
        c = ctx.pt[(x, y)]
        S2 = ctx.pt_members[c]
        Rm = {ctx.pt[(b, a)] for (a, b) in S2}
        S1 = [pp for (a, b) in ctx.t2_members[ctx.t2[(x, y)]] for pp in ((a, b), (b, a))
              if ctx.pt[pp] != c and ctx.pt[pp] not in Rm]
        print('   at (u, v) = (x, y): S2 =', S2, ' S1 =', S1)
        print('   c_PP (T+):', c_PP(ctx))
        print('   c_TW (W3):', c_TW(ctx), flush=True)
        return
    print('no seed in range satisfied C0, |Aut| = 2, H1 and cyclic MG')


if __name__ == '__main__':
    main()
