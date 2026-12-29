#!/usr/bin/env python3
"""G = S - v for a strongly regular S from a graph6 file (one explicit graph per run).
usage: srg_run.py <file.g6> <index> [v ...]     (no v: orbit report for S only)
Per t: number of degree-feasible traces, profile mates (nu != N(t)), and for each mate whether it
is isomorphic to G (networkx VF2) and whether it equals the role swap nu = N_S(v) minus t."""
import sys, os
import networkx as nx
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../../tools/search'))
from lad import *
from small_graphs import canon

def main():
    lines = open(sys.argv[1]).read().split()
    S = nx.from_graph6_bytes(lines[int(sys.argv[2])].encode())
    N = S.number_of_nodes()
    AS = adj_of(S)
    # classes of the cards S - w under isomorphism (canonical forms): w ~ w' iff same Aut(S)-orbit
    # when S is regular (the deleted vertex is recovered as the one joined to the low-degree vertices)
    keys = {}
    for w in range(N):
        keys.setdefault(canon(nx.from_numpy_array(delete(AS, w))), []).append(w)
    orbits = sorted(keys.values(), key=lambda o: (len(o), o))
    print(f"S: index {sys.argv[2]} N={N} degree set={sorted(set(AS.sum(axis=1).tolist()))} "
          f"card classes (=vertex orbits): sizes {[len(o) for o in orbits]}")
    print("fixed vertices of Aut(S):", [o[0] for o in orbits if len(o) == 1])
    for v in map(int, sys.argv[3:]):
        idx = [i for i in range(N) if i != v]          # G vertex j is S vertex idx[j]
        A = delete(AS, v)
        G = nx.from_numpy_array(A)
        n = N - 1
        nontame = 0
        allmates = {}
        for t in range(n):
            m, total = mates(A, t)
            if m is None:
                print(f"  t={t}: too many candidates"); continue
            swap = tuple(sorted(j for j in range(n) if j != t and AS[v, idx[j]]))
            flags = []
            for nu in m:
                K = nx.from_numpy_array(reattach(A, t, nu))
                iso = nx.is_isomorphic(G, K)
                flags.append((iso, nu == swap))
                allmates[(t, nu)] = canon(K)
            bad = sum(1 for iso, _ in flags if not iso)
            if bad: nontame += 1
            print(f"  v={v} t={t} (S-vertex {idx[t]}) deg={int(A[t].sum())} candidates={total} mates={len(m)} "
                  f"iso-to-G={sum(1 for i,_ in flags if i)} role-swap={sum(1 for _,s in flags if s)}")
        classes = {}
        cG = canon(G)
        for (t, nu), k in allmates.items():
            if k != cG:
                classes.setdefault(k, set()).add(t)
        sizes = sorted((len(s) for s in classes.values()), reverse=True)
        print(f"v={v}: n={n} vertices with a non-isomorphic mate: {nontame} of {n}  "
              f"=> rung 1 {'YES' if nontame == n else 'no'}")
        print(f"v={v}: classes of mates not isomorphic to G (canonical form): {len(classes)}; vertices covered by one class, largest first: {sizes}"
              f"  => rung 2 {'YES' if sizes and sizes[0] == n else 'no'}")

main()
