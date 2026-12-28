#!/usr/bin/env python3
"""r77 PCPOS: literal evaluation of the two G-only clauses of `pcat_of_t0` (r77_pcpos.lean):
  ClassPtd G u v : every ordered pair (r, s), r != s, with G-{r,s} ~ G-{u,v} has
                   (G-r, s) ~ (G-v, u)  or  (G-r, s) ~ (G-u, v)   (pointed cards);
  T0Orb G u v    : for every automorphism rho of G-{u,v} and every N (u not in N) with
                   N \\ {v} = rho^{-1}(N(u)) or rho^{-1}(N(v)) on V \\ {u,v}, if (G-u)+(u~N) has the
                   profile of G then some automorphism phi of G-u has phi^{-1}(N(u)) = N.
networkx VF2 only.  Evidence, not a result.
Usage: python3 t0_eval.py NAME[=graph6] ..."""
import itertools, os, sys
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from lit_check import sub, iso, prof, reext


def from_g6(s):
    data = [ord(c) - 63 for c in s]
    n = data[0]; bits = []
    for d in data[1:]:
        bits += [(d >> i) & 1 for i in (5, 4, 3, 2, 1, 0)]
    G = nx.Graph(); G.add_nodes_from(range(n)); k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]: G.add_edge(i, j)
            k += 1
    return G


def evaluate(name, G, cap=20000):
    n = G.number_of_nodes()
    P = prof(G)
    # exact classes of 2-cards and of pointed cards by WL-hash buckets + VF2
    def classes(items, build):
        reps, cid = {}, {}
        for it in items:
            Hh = build(it)
            h = (nx.weisfeiler_lehman_graph_hash(Hh, node_attr='m', iterations=3), Hh.number_of_edges())
            for (rep, c) in reps.setdefault(h, []):
                if iso(rep, Hh): cid[it] = c; break
            else:
                c = (h, len(reps[h])); reps[h].append((Hh, c)); cid[it] = c
        return cid
    ordered = list(itertools.permutations(range(n), 2))
    two = classes([p for p in ordered if p[0] < p[1]], lambda p: sub(G, set(p)))
    two.update({(b, a): c for (a, b), c in list(two.items())})
    ptd = classes(ordered, lambda p: sub(G, {p[0]}, p[1]))
    autc = {}
    def auts(S):
        k = frozenset(S)
        if k not in autc:
            Hh = sub(G, set(S))
            autc[k] = list(itertools.islice(GraphMatcher(Hh, Hh).isomorphisms_iter(), cap))
        return autc[k]
    cnt = dict(pairs=0, cls=0, t0=0, both=0); goodpairs = []
    for (u, v) in ordered:
        cnt['pairs'] += 1
        cp = all(ptd[p] in (ptd[(v, u)], ptd[(u, v)]) for p in ordered if two[p] == two[(u, v)])
        Nu = set(G[u])
        orbit = {frozenset(x for x in phi if phi[x] in Nu) for phi in auts({u})}   # phi^{-1}(N(u))
        t0 = True
        for rho in auts({u, v}):
            for src in (u, v):
                tgt = set(G[src]) - {u, v}
                core = frozenset(x for x in rho if rho[x] in tgt)
                for N in (core, core | {v}):
                    if N in orbit: continue
                    if prof(reext(G, u, N)) == P:
                        t0 = False
        cnt['cls'] += cp; cnt['t0'] += t0; cnt['both'] += (cp and t0)
        if cp and t0: goodpairs.append((u, v))
    print(f'== {name}: n={n}  ordered pairs={cnt["pairs"]}  ClassPtd={cnt["cls"]}  T0Orb={cnt["t0"]}  both={cnt["both"]}'
          f'  first pairs with both: {goodpairs[:4]}')
    sys.stdout.flush()
    return cnt, goodpairs


KNOWN = {
    'CE12': 'KqIUVHqMSxHq', 'CE14': 'MuxpowM@sFWMwM[F?', 'hz48': 'S?bFFb~?F`}A{D{F]BW^wBv_NTg]do]ek',
    'TW4': 'PQYWOKB?~~~~roro}]^feKK{', 'K10': 'OQ`@Wys]FByUBK?rWFp`~', 'A': 'Q~~zx{^BwN_^?^?NoB}?^w@~oBw',
    'DS8': 'Urh^xfKNMB}NoU{v`}ny|o\\BMa}?`pyBGANxoFJ?', 'DT93': 'NrhP_FrNXbFzNo~C^`?', 'half6': 'K??CEB_{Fo^_',
}
if __name__ == '__main__':
    for a in sys.argv[1:]:
        name, s = a.split('=', 1) if '=' in a else (a, KNOWN[a])
        evaluate(name, from_g6(s))
