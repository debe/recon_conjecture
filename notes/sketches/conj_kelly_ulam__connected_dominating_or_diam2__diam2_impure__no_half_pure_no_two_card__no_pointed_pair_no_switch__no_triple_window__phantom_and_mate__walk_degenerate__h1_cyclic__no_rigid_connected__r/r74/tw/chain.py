#!/usr/bin/env python3
"""Round 74 (line TW): clause profile of explicit chain graphs (every vertex but two is the
exact splitter of a near-twin pair), to test the candidate implication
  positive leaf conjuncts  ==>  T+ or W3.
  half(m)   : half graph on a_1..a_m, b_1..b_m, a_i ~ b_j iff i <= j   (dominating edge a_1 b_m)
Explicit graphs only; evidence about a candidate lemma, not a result.
Usage (repository root): PYTHONPATH=tools/search python3 chain.py half 6 [full] | halfz 5 | hz 4 <seed> [full]
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
RD = os.path.abspath(os.path.join(HERE, '..', '..'))
R44 = os.path.join(RD, '..', os.path.basename(RD).split('__h1_cyclic')[0] + '__no_h1', 'r44_member')
sys.path.insert(0, R44)
from eval_leaf import Gr, Ctx, evaluate, verdict, c_PP, c_TW, c_C0, h1_involutions, tau_acyclic


def half(m):
    return Gr(2 * m, [(i, m + j) for i in range(m) for j in range(m) if i <= j], f'half({m})')


def halfz(m):
    """half(m) plus six vertices constant on each side (p: all; o: none; w, v: side A only;
    w', v': side B only) joined by o~p, o~v, o~v', v~w, v'~w', w~w'.  Both diameters are 2
    (hand-derived in handoff.md section 4; the script re-checks C0)."""
    E = [(i, m + j) for i in range(m) for j in range(m) if i <= j]
    p, o, w, w2, v, v2 = range(2 * m, 2 * m + 6)
    A, B = range(m), range(m, 2 * m)
    E += [(a, p) for a in A] + [(b, p) for b in B]
    E += [(a, w) for a in A] + [(a, v) for a in A] + [(b, w2) for b in B] + [(b, v2) for b in B]
    E += [(o, p), (o, v), (o, v2), (v, w), (v2, w2), (w, w2)]
    return Gr(2 * m + 6, E, f'halfz({m})')


def hz(m, seed=0):
    """half(m) plus 2m + 4 vertices constant on each side, all of the degree 2m + 2 of the two
    non-splitters a_1, b_m:  p (all of A and B; p ~ w_1, w'_1),  o (none; o ~ all of W and W'),
    W = w_1..w_k (all of A), W' = w'_1..w'_k (all of B), k = m + 1, with a seeded tau-invariant
    graph on W u W' of degrees k - 1 at w_1, w'_1 and k elsewhere.  Design: handoff.md section 4.
    The script re-checks C0, H1 and the matching graph; nothing is assumed."""
    import itertools, random
    k = m + 1
    A, B = list(range(m)), list(range(m, 2 * m))
    p, o = 2 * m, 2 * m + 1
    W = [2 * m + 2 + i for i in range(k)]
    W2 = [2 * m + 2 + k + i for i in range(k)]
    E = [(i, m + j) for i in range(m) for j in range(m) if i <= j]
    E += [(a, p) for a in A] + [(b, p) for b in B] + [(p, W[0]), (p, W2[0])]
    E += [(o, w) for w in W + W2]
    E += [(a, w) for a in A for w in W] + [(b, w) for b in B for w in W2]
    rnd = random.Random(seed)
    want = [k - 1] + [k] * (k - 1)
    while True:
        deg = [0] * k
        Q = []
        for i, j in itertools.combinations(range(k), 2):
            if rnd.random() < 0.5:
                Q += [(W[i], W[j]), (W2[i], W2[j])]; deg[i] += 1; deg[j] += 1
            if rnd.random() < 0.5:
                Q += [(W[i], W2[j]), (W[j], W2[i])]; deg[i] += 1; deg[j] += 1
        for i in range(k):
            if rnd.random() < 0.5:
                Q += [(W[i], W2[i])]; deg[i] += 1
        if deg == want:
            break
    return Gr(4 * m + 4, E + Q, f'hz({m},{seed})')


FAM = {'half': half, 'halfz': halfz, 'hz': hz}

if __name__ == '__main__':
    fam, m = sys.argv[1], int(sys.argv[2])
    seed = int(sys.argv[3]) if len(sys.argv) > 3 and sys.argv[3].isdigit() else None
    G = FAM[fam](m) if seed is None else FAM[fam](m, seed)
    full = sys.argv[-1] == 'full'
    ctx = Ctx(G)
    print('==', G.name, 'n', G.n, 'graph6', G.g6(), '|Aut|', ctx.order)
    print('   C0 (D2 form):', c_C0(ctx))
    taus, note = h1_involutions(ctx)
    print('   H1:', note, ' cyclic MG:', [not tau_acyclic(G, [t[v] for v in G.V]) for t in (taus or [])])
    print('   T+ (c_PP):', c_PP(ctx))
    print('   W3 (c_TW):', c_TW(ctx), flush=True)
    if full:
        res = evaluate(G, budget=600)
        print('   conjunct values (True = leaf conjunct holds):', {k: res[k][0] for k in res if not k.startswith('_')})
