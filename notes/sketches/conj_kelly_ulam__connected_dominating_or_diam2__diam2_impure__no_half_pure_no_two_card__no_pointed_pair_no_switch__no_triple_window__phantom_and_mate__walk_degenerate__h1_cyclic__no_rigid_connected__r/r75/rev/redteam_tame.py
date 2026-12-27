#!/usr/bin/env python3
"""r75 red team: attack on the candidate Prop `ResidualTameTriple` (r75_rigid.lean):
    C0 connected, C1 co-connected, C2 both diameters <= 2, C15 an involutive automorphism with
    integral H1, C16 every such involution has a cyclic matching graph   ==>   TameTriple n G.

Fidelity of the encoding (to the Lean text): positive() and tame_exists() transcribe the Lean
definitions clause by clause (H1w via the rational left kernel of [A^k 1 (k < n) | degree
indicators]; C16 over ALL involutive automorphisms, identity included; T1Empty with the degree
window on deg p1 and the mate clause (G-p1,p2,p3) ~ (G-y',x',z') for (x',y',z') in T2; the
automorphism clause over every TT triple and every 2-card automorphism fixing z).  Exact VF2
isomorphism, WL hash only as a bucket.  Not cross-checked against a brute force over bijections.

Modes
  claim(G)                       : for tools/search/small_graphs.py counterexample
  python3 redteam_tame.py tau N SEEDS [FIX] : random tau-invariant graphs on N vertices
"""
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from rev_check import positive, pcard, Classes, deg, diam_le2, from_g6

STATS = {'graphs': 0, 'positive': 0}


def relabel(G):
    return nx.convert_node_labels_to_integers(G, ordering='sorted')


def tame_exists(G):
    n = G.number_of_nodes()
    P, T = Classes(), Classes()
    trip = list(itertools.permutations(range(n), 3))
    pc = {t: P.cid(pcard(G, {t[0]}, [t[1], t[2]])) for t in trip}
    tc = {t: T.cid(pcard(G, {t[0], t[1]}, [t[2]])) for t in trip}
    byp, byt = {}, {}
    for t in trip:
        byp.setdefault(pc[t], []).append(t)
        byt.setdefault(tc[t], []).append(t)
    autcache = {}

    def aut_ok(x, y, z):
        if (x, y, z) not in autcache:
            Nx = set(G[x])
            H = pcard(G, {x, y}, [z])
            ok = True
            for g in GraphMatcher(H, H, node_match=lambda a, b: a['m'] == b['m']).isomorphisms_iter():
                if not (all((g[s] in Nx) == (s in Nx) for s in g) or
                        all(deg(G, g[s]) == deg(G, s) for s in g)):
                    ok = False
                    break
            autcache[(x, y, z)] = ok
        return autcache[(x, y, z)]
    for c, T2 in byp.items():
        u, v, w = T2[0]
        mates = {pc[(y, x, z)] for (x, y, z) in T2}
        a, dv = G.has_edge(u, v), deg(G, v)

        def window(p1):
            d = deg(G, p1)
            return (d + 1 == dv or d == dv) if a else (d == dv or d == dv + 1)
        if any(window(t[0]) and pc[t] not in mates for t in byt[tc[(u, v, w)]]):
            continue
        if all(aut_ok(*t) for t in T2):
            return (u, v, w)
    return None


def claim(G):
    G = relabel(G)
    STATS['graphs'] += 1
    if G.number_of_nodes() < 4:
        return True
    if not (diam_le2(G) and diam_le2(nx.complement(G))):
        return True
    out, _ = positive(G, 'D')
    if not out['ok']:
        return True
    STATS['positive'] += 1
    print('positive graph', nx.to_graph6_bytes(G, header=False).decode().strip(), out, flush=True)
    return tame_exists(G) is not None


def tau_graph(n, fix, seed):
    rnd = random.Random(seed)
    tau = list(range(n))
    for i in range((n - fix) // 2):
        tau[2 * i], tau[2 * i + 1] = 2 * i + 1, 2 * i
    G = nx.Graph()
    G.add_nodes_from(range(n))
    seen = set()
    for a, b in itertools.combinations(range(n), 2):
        e = frozenset((a, b))
        if e in seen:
            continue
        cls = {e, frozenset((tau[a], tau[b]))}
        seen |= cls
        if rnd.random() < 0.5:
            G.add_edges_from(tuple(c) for c in cls if len(c) == 2)
    return G


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'sanity':
    for nm, g6 in [('TW4', 'PQYWOKB?~~~~roro}]^feKK{'), ('K10', 'OQ`@Wys]FByUBK?rWFp`~')]:
        print(nm, 'tame triple', tame_exists(from_g6(g6)), flush=True)

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'tau':
    n, seeds = int(sys.argv[2]), int(sys.argv[3])
    fix = int(sys.argv[4]) if len(sys.argv) > 4 else n % 2
    bad = 0
    for s in range(seeds):
        G = tau_graph(n, fix, s)
        if not claim(G):
            bad += 1
            print('WITNESS (no tame triple):', nx.to_graph6_bytes(G, header=False).decode().strip(), flush=True)
    print('tau mode n', n, 'fix', fix, 'seeds', seeds, STATS, 'witnesses', bad)
