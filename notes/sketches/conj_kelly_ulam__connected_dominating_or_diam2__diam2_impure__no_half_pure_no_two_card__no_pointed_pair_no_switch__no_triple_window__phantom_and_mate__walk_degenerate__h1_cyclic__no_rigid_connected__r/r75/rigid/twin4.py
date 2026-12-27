#!/usr/bin/env python3
"""Round 75 (line RIGID): ONE explicit witness against `ResidualRigidTriple` as typed in
r74_tw.lean.  A graph with the positive D conjuncts (connected, co-connected, both diameters
<= 2, an integral-H1 involution tau, cyclic matching graph) and m >= 4 tau-orbits {a, tau a}
that are twin pairs of G.  Any 2-card G - {u, v} keeps at least two intact twin pairs, so for
every w a twin transposition fixes w: the first clause of `RigidTriple` fails at every triple.
The twin transpositions preserve every neighbourhood and every degree, so W3 is not affected.

Construction: tau has k generic moved orbits, m twin moved orbits and f fixed points; a seeded
random tau-invariant graph in which each twin orbit is joined to every other orbit completely
or not at all (the edge a ~ tau a is free).  The script draws seeds until the positive
conjuncts hold, then evaluates RigidTriple (residual.py), W3 (round-44 evaluator) and the weak
residual `TameTriple` (T1 empty and the W3 automorphism clause).
Evidence about a candidate Prop, not a result.  Usage (repository root):
  PYTHONPATH=tools/search python3 twin4.py [k] [m] [f] [max_seeds]
"""
import itertools, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
RD = os.path.abspath(os.path.join(HERE, '..', '..'))
R44 = os.path.join(RD, '..', os.path.basename(RD).split('__h1_cyclic')[0] + '__no_h1', 'r44_member')
sys.path.insert(0, R44); sys.path.insert(0, RD); sys.path.insert(0, os.path.join(RD, 'r74', 'tw'))
from eval_leaf import Gr, Ctx, c_C0, c_PP, c_TW, h1_involutions, tau_acyclic, aut_group


def build(k, m, f, seed):
    n = 2 * (k + m) + f
    tau = list(range(n))
    for i in range(k + m):
        tau[2 * i], tau[2 * i + 1] = 2 * i + 1, 2 * i
    twin_orb = set(range(k, k + m))
    orb = lambda v: v // 2 if v < 2 * (k + m) else (k + m) + (v - 2 * (k + m))
    rnd = random.Random(seed)
    E, seen = set(), set()
    for a, b in itertools.combinations(range(n), 2):
        e = frozenset((a, b))
        if e in seen:
            continue
        oa, ob = orb(a), orb(b)
        if oa != ob and (oa in twin_orb or ob in twin_orb):
            cls = {frozenset((x, y)) for x in range(n) for y in range(n)
                   if orb(x) == oa and orb(y) == ob}
        else:
            cls = {e, frozenset((tau[a], tau[b]))}
        seen |= cls
        if rnd.random() < 0.5:
            E |= cls
    return n, [tuple(sorted(e)) for e in E], tau


def weak_rigid_triple(ctx):
    """TameTriple: exists a triple with T1 empty and the W3 automorphism clause on all of T2."""
    G = ctx.G
    rep, tt1, tt2, m1, m2 = ctx.triples()
    cnt, first, strong = 0, None, 0
    for r in sorted(set(rep.values())):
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
        ok = True
        for (x, y, z) in T2m:
            A = G.sub([x, y])
            gens, _ = aut_group(A, [[z], [t for t in A if t != z]])
            Nx = G.adj[x] - {y}
            a1 = all(frozenset(g[t] for t in Nx) == Nx for g in gens)
            a2 = all(G.deg[g[t]] == G.deg[t] for g in gens for t in A)
            if not (a1 or a2):
                ok = False
                break
        if ok:
            cnt += 1
            first = first or r
        A2 = G.sub([u, v])
        _, o = aut_group(A2, [[w], [t for t in A2 if t != w]])
        if o == 1:
            strong += 1
    return len(set(rep.values())), cnt, first, strong


def main():
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    m = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    f = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    mx = int(sys.argv[4]) if len(sys.argv) > 4 else 400
    for seed in range(mx):
        n, E, tau = build(k, m, f, seed)
        G = Gr(n, E, f'twin_{k}_{m}_{f}_{seed}')
        ctx = Ctx(G)
        if not c_C0(ctx)[0]:
            continue
        taus, note = h1_involutions(ctx)
        if not taus or tau not in [[t[v] for v in range(n)] for t in taus]:
            continue
        if tau_acyclic(G, tau):
            continue
        twins = [(a, tau[a]) for a in range(n) if a < tau[a]
                 and G.adj[a] - {tau[a]} == G.adj[tau[a]] - {a}]
        print('seed', seed, 'n', n, 'edges', len(E), 'graph6', G.g6())
        print('   C0 (D2):', c_C0(ctx), ' |Aut G| =', ctx.order, ' H1:', note,
              ' H1 involutions:', len(taus), ' matching graph acyclic:', tau_acyclic(G, tau))
        print('   tau =', tau)
        print('   twin tau-orbits:', twins)
        print('   c_PP (T+):', c_PP(ctx))
        print('   c_TW (W3):', c_TW(ctx), flush=True)
        tot, cnt, first, strong = weak_rigid_triple(ctx)
        print('   triple reps', tot, ' TameTriple reps', cnt, 'first', first,
              ' RigidTriple reps (trivial w-stabiliser and T1 empty)', strong, flush=True)
        return
    print('no seed in range satisfied the positive conjuncts')


if __name__ == '__main__':
    main()
