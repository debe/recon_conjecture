#!/usr/bin/env python3
"""Round 82, line RUNG2, first evaluator (evidence only, never a result).
For ONE named ambient graph H and r, take every r-subset S (or a chunk of them) and G = H - S.
Per isomorphism class of G (canonical form) write one record:
  spec, S, gkey (hash of canonical form), pkey (hash of the multiset of walk profiles),
  cards = [[hash of canonical form of G - t, hash of profile of t in G] for every t].
Profiles: closed-walk and total-walk numbers for lengths 0..n modulo two primes (a filter; a
reported rung-2 pair must be re-verified exactly by verify_pair.py).
usage: amb.py <spec> <r> <outfile> [chunk i m]"""
import sys, os, itertools, json, hashlib
import numpy as np
import networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '../../../../../tools/search'))
from small_graphs import canon
from graphs import named
P1, P2 = 268435399, 268435367

def h(x):
    return hashlib.sha1(repr(x).encode()).hexdigest()[:16]

def profiles(A):
    n = A.shape[0]
    out = [[] for _ in range(n)]
    for P in (P1, P2):
        M = np.eye(n, dtype=np.int64)
        for _ in range(n + 1):
            d = np.diagonal(M); s = M.sum(axis=1) % P
            for v in range(n):
                out[v].append((int(d[v]), int(s[v])))
            M = (M @ A) % P
    return [tuple(p) for p in out]

def main():
    spec, r, outfile = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    ci, cm = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 4 else (0, 1)
    H = named(spec)
    N = H.number_of_nodes()
    AH = nx.to_numpy_array(H, nodelist=sorted(H.nodes()), dtype=np.int64)
    seen = {}
    with open(outfile, 'w') as f:
        for k, S in enumerate(itertools.combinations(range(N), r)):
            if k % cm != ci:
                continue
            idx = [i for i in range(N) if i not in S]
            A = AH[np.ix_(idx, idx)]
            G = nx.from_numpy_array(A)
            gk = h(canon(G))
            if gk in seen:
                seen[gk] += 1
                continue
            seen[gk] = 1
            pr = profiles(A)
            n = len(idx)
            cards = []
            for t in range(n):
                jd = [i for i in range(n) if i != t]
                cards.append([h(canon(nx.from_numpy_array(A[np.ix_(jd, jd)]))), h(pr[t])])
            f.write(json.dumps({'spec': spec, 'S': S, 'gkey': gk, 'pkey': h(sorted(pr)), 'cards': cards,
                                'deg': sorted(int(x) for x in A.sum(axis=1))}) + '\n')
    print(f"{spec} r={r} chunk {ci}/{cm}: N={N} classes written {len(seen)} (subsets {sum(seen.values())})")

main()
