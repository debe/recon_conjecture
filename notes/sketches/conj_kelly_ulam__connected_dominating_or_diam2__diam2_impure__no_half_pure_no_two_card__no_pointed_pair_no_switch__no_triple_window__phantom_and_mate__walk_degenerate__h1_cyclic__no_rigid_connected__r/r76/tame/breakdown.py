#!/usr/bin/env python3
"""r76 TAME: why CE(N, C) = Cay(Z_N, C) + edge {0,1} has no W3 witness: per-triple breakdown.
Uses only rev_check primitives (pcard, Classes, VF2).  Explicit graph only.  Evidence.
Usage: python3 breakdown.py <r75/rev dir> N c1,c2,...  [removed]"""
import itertools, sys, collections
REV = sys.argv[1]; sys.path.insert(0, REV)
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from rev_check import positive, Classes, pcard, deg, sep, automorphisms

N = int(sys.argv[2]); half = [int(x) for x in sys.argv[3].split(',')]
C = sorted(set(half) | {(-c) % N for c in half})
G = nx.Graph(); G.add_nodes_from(range(N))
G.add_edges_from((a, (a + c) % N) for a in range(N) for c in C)
if G.has_edge(0, 1): G.remove_edge(0, 1)
else: G.add_edge(0, 1)
n = N
out, taus = positive(G, 'D')
print('CE', N, half, 'C', C, 'edge {0,1}', 'added' if 1 not in C else 'removed', 'm', G.number_of_edges())
print('g6', nx.to_graph6_bytes(G, header=False).decode().strip())
print('positive conjuncts', out)
tau = taus[0]; print('tau', tau, 'fixed points', [x for x in range(n) if tau[x] == x])
print('degrees', dict(collections.Counter(deg(G, x) for x in range(n))), 'special', [x for x in range(n) if deg(G, x) != deg(G, 5)])

def auts(removed, marks=()):
    H = pcard(G, set(removed), list(marks))
    return [g for g in GraphMatcher(H, H, node_match=lambda a, b: a['m'] == b['m']).isomorphisms_iter()]
print('|Aut(G - x)| for x = 0..n-1:', [len(auts({x})) for x in range(n)])
two = {(x, y): len(auts({x, y})) for x, y in itertools.combinations(range(n), 2)}
print('|Aut(G - {0,x})| x = 2..n-1:', [two[(0, x)] for x in range(2, n)], ' |Aut(G-{0,1})|', two[(0, 1)])
print('pairs {x,y} disjoint from {0,1} with nontrivial Aut(G-{x,y}):', sum(1 for (x, y), k in two.items() if k > 1 and x > 1))

P, T = Classes(), Classes()
trip = list(itertools.permutations(range(n), 3))
pc = {t: P.cid(pcard(G, {t[0]}, [t[1], t[2]])) for t in trip}
tc = {t: T.cid(pcard(G, {t[0], t[1]}, [t[2]])) for t in trip}
byp, byt = collections.defaultdict(list), collections.defaultdict(list)
for t in trip:
    byp[pc[t]].append(t); byt[tc[t]].append(t)

def window(u, v, p1):
    d, dv = deg(G, p1), deg(G, v)
    return (d + 1 == dv or d == dv) if G.has_edge(u, v) else (d == dv or d == dv + 1)

def aut_clause(x, y, z):
    Nx = set(G[x])
    for g in auts({x, y}, (z,)):
        if not (all((g[s] in Nx) == (s in Nx) for s in g) or all(deg(G, g[s]) == deg(G, s) for s in g)):
            return False
    return True

reason = collections.Counter(); detail = collections.defaultdict(list)
for c, T2 in byp.items():
    u, v, w = T2[0]
    mates = {pc[(y, x, z)] for (x, y, z) in T2}
    T1 = [t for t in byt[tc[(u, v, w)]] if window(u, v, t[0]) and pc[t] not in mates]
    selfmate = pc[(u, v, w)] in mates
    inwin = window(u, v, u)
    autc = all(aut_clause(*t) for t in T2)
    count_ok = len(T1) < len(T2)
    if inwin and not selfmate:
        key = 'A: deg u in window, not self-mate (T2 subset T1)'
        assert not count_ok
    elif not count_ok and not autc: key = 'B+C: |T1|>=|T2| and aut clause fails'
    elif not count_ok: key = 'B: |T1| >= |T2| (aut clause holds)'
    elif not autc: key = 'C: aut clause fails (|T1| < |T2|)'
    else: key = 'W3 WITNESS'
    reason[key] += len(T2)
    detail[key].append((T2[0], len(T1), len(T2), 'sep' if not inwin else 'win', 'selfmate' if selfmate else ''))
print('ordered triples', len(trip), 'pointed-card classes', len(byp))
for k, c in sorted(reason.items()):
    print(f'  {c:6d} triples  {k}   e.g. {detail[k][:3]}')
sepfirst = sorted({(t[0], t[1]) for t in trip if not window(t[0], t[1], t[0])})
print('degree-separated ordered pairs (u,v):', len(sepfirst), 'all meet {0,1}:', all(set(p) & {0, 1} for p in sepfirst))
print('self-mate classes:', sum(1 for k in detail for d in detail[k] if d[4]))
