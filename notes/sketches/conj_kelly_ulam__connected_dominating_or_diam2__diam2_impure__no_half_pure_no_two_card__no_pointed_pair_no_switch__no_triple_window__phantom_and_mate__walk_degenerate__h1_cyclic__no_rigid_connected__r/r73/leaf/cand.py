#!/usr/bin/env python3
"""Round 73 (line LEAF): full clause profile of two explicit structural candidates.
  A = C19^5 - v      (n = 18; the round-44 near miss; adds the clauses introduced after round 44)
  B = Cay(Z3^3, C) - 0 (n = 26; odd abelian group with inversion, 2-cards on lines carry S3)
Explicit graphs only, no enumeration of graph classes.  Evidence, not a result.
Outcome (cand.log): A is fully profiled.  B does not exist: the seeded search over connection sets
finds none with integral H1, for a structural reason (handoff.md, section 4): H1 needs the walk and
degree vectors to SPAN the tau-invariant functions (13 dimensions here), but all eigenvalues of
Cay(Z3^3, C) are rational integers 3a - |C|/2 with a in 0..4, so the walk space has dimension <= 6.
Evaluators reused (fidelity: see their own docstrings / r44 report section 3-4):
  r44 eval_leaf.evaluate      : C0, P, D, N, GLUE, PP(T+), SW(T), AB(U), CR1(DWC1), WR, BS4, TW(W3),
                                PH(PC+), H1, CYC, RC, g, q, p
  r52 review_witness.report   : PinX, RigidHub (h), PinObsY (y)
  r57 redteam_wf_profiles.analyse : WD / WF (only when the cycle rank of the matching graph is <= 22)
Usage: PYTHONPATH=tools/search python3 cand.py [A] [B]      (from the repository root)
"""
import itertools, os, sys, random
import numpy as np
import networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
RD = os.path.abspath(os.path.join(HERE, '..', '..'))
R44 = os.path.join(RD, '..', os.path.basename(RD).split('__h1_cyclic')[0] + '__no_h1', 'r44_member')
sys.path.insert(0, R44); sys.path.insert(0, os.path.join(RD, 'r52_card')); sys.path.insert(0, os.path.join(RD, 'r57'))
from eval_leaf import Gr, evaluate, verdict
import review_witness as rw
import redteam_wf_profiles as wf


def cand_A():
    n0, k = 19, 5
    V = list(range(1, n0))
    E = [(a - 1, b - 1) for a in V for b in V if a < b and min((a - b) % n0, (b - a) % n0) <= k]
    tau = [(n0 - v) - 1 for v in V]
    return 'A=C19^5-v', len(V), E, tau


def cand_B(seed=1):
    pts = [p for p in itertools.product(range(3), repeat=3) if any(p)]
    idx = {p: i for i, p in enumerate(pts)}
    neg = lambda p: tuple((-x) % 3 for x in p)
    reps = [p for p in pts if p < neg(p)]
    rnd = random.Random(seed)
    for trial in range(2000):
        m = rnd.choice([4, 5, 6, 7])
        C = set()
        for p in rnd.sample(reps, m):
            C.add(p); C.add(neg(p))
        E = [(idx[a], idx[b]) for a in pts for b in pts if idx[a] < idx[b]
             and tuple((x - y) % 3 for x, y in zip(a, b)) in C]
        G = nx.Graph(); G.add_nodes_from(range(26)); G.add_edges_from(E)
        if not (nx.is_connected(G) and nx.diameter(G) <= 2): continue
        Gc = nx.complement(G)
        if not (nx.is_connected(Gc) and nx.diameter(Gc) <= 2): continue
        # walk + degree rank must equal the number of +-orbits (13): floating screen, exact later
        A = nx.to_numpy_array(G); w = np.ones(26); vs = []
        for _ in range(27):
            vs.append(w / np.linalg.norm(w)); w = A.dot(w)
        deg = A.sum(1)
        for d in set(deg): vs.append((deg == d).astype(float))
        if np.linalg.matrix_rank(np.array(vs), tol=1e-7) != 13: continue
        tau = [idx[neg(p)] for p in pts]
        print('   B: connection set (one of each +-pair):', sorted(p for p in C if p < neg(p)), 'trial', trial)
        return 'B=Cay(Z3^3,C)-0', 26, E, tau
    raise SystemExit('no connection set found')


def run(name, n, E, tau):
    G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E)
    print('==', name, 'n', n, 'edges', len(E), 'graph6', nx.to_graph6_bytes(G, header=False).decode().strip(), flush=True)
    res = evaluate(Gr(n, E, name), budget=900)
    v, fail, unk = verdict(res)
    print('   r44 conjunct values (True = leaf conjunct holds):', {k: res[k][0] for k in res if not k.startswith('_')})
    print('   |Aut|', res['_aut'], 'verdict', v, 'fails', fail, 'undecided', unk, flush=True)
    rw.report(name, n, E, verbose=False)
    sys.stdout.flush()
    A = nx.to_numpy_array(G, nodelist=range(n), dtype=int)
    reps = [x for x in range(n) if x < tau[x]]
    me = sum(1 for i, j in itertools.combinations(reps, 2) if A[i, j] != A[i, tau[j]])
    Mg = nx.Graph(); Mg.add_nodes_from(reps)
    Mg.add_edges_from((i, j) for i, j in itertools.combinations(reps, 2) if A[i, j] != A[i, tau[j]])
    cr = me - len(reps) + nx.number_connected_components(Mg)
    print('   matching graph: reps', len(reps), 'edges', me, 'cycle rank', cr, flush=True)
    if cr <= 22:
        wf.analyse(name, n, A.tolist(), tau, lp_all=False)
    else:
        print('   WD/WF: not evaluated (cycle rank too large for the class enumeration)')
    sys.stdout.flush()


if __name__ == '__main__':
    which = sys.argv[1:] or ['A', 'B']
    if 'A' in which: run(*cand_A())
    if 'B' in which: run(*cand_B())
