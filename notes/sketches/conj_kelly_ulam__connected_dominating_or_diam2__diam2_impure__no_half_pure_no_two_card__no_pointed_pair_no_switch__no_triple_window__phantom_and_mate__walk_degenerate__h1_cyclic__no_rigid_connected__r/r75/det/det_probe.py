#!/usr/bin/env python3
"""Round 75 (line DET) sanity probe: ORDERED pairs (u, v); explicit graphs only; evidence, not a result.

TwoCardDet G u v (Lean, r74): every K agreeing with G off u, deg_K u = deg_G u, with a card
K - p ~ G - v at some p != u, is isomorphic to G.  By `phantom_two_card` (and its converse,
r75 `ext_of_triple`) such K are exactly the triples (p, q, psi), psi : G-{u,p} ~ G-{v,q}, p != u, q != v,
N_K(u) \\ {p} = psi^{-1}(N(q) \\ {v}), and p in N_K(u) decided by the degree.
Per ordered pair: det = 1 iff no such K is non-isomorphic to G.
Also reports the phantoms that survive (a) Sum deg^2 = Sum deg^2 (b) degree multiset (c) full PCprofile.
"""
import itertools, os, sys, random
from collections import Counter
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, *(['..'] * 5), 'tools', 'search'))
from small_graphs import canon
CAP = 20000

def mk(n, edges):
    g = nx.Graph(); g.add_nodes_from(range(n)); g.add_edges_from(edges); return g
def dsig(g):
    return Counter((g.degree(x), sum(g.degree(y) for y in g[x])) for x in g)
def minus(g, S):
    h = g.copy(); h.remove_nodes_from(S); return h
def ckey(g):
    return canon(nx.convert_node_labels_to_integers(g))

def probe(name, g, verbose=False):
    n = g.number_of_nodes()
    two = {}
    for a, b in itertools.combinations(range(n), 2):
        two[(a, b)] = two[(b, a)] = ckey(minus(g, [a, b]))
    cg = ckey(g); sig = dsig(g); degms = Counter(dict(g.degree()).values()); ssq = sum(d*d for _, d in g.degree())
    auts = list(itertools.islice(GraphMatcher(g, g).isomorphisms_iter(), 5000))
    orb = {x: frozenset(a[x] for a in auts) for x in g}
    print(f'== {name}: n={n}, m={g.number_of_edges()}, |Aut G|={len(auts)}, '
          f'diam={nx.diameter(g) if nx.is_connected(g) else None}, co-diam='
          f'{nx.diameter(nx.complement(g)) if nx.is_connected(nx.complement(g)) else None}')
    # cache isomorphisms between 2-cards by unordered pair of pairs
    isoc = {}
    def isos(a, b):
        k = (a, b)
        if k not in isoc:
            A, B = minus(g, list(a)), minus(g, list(b))
            isoc[k] = list(itertools.islice(GraphMatcher(A, B).isomorphisms_iter(), CAP))
        return isoc[k]
    tot = Counter(); detpairs = []; rows = []; types = Counter()
    for u in range(n):
        N0 = frozenset(g[u]); d = len(N0)
        for v in range(n):
            if v == u: continue
            Ns = {}
            for p in range(n):
                if p == u: continue
                for q in range(n):
                    if q == v or two[(u, p)] != two[(v, q)]: continue
                    tgt = set(g[q]) - {v}
                    for psi in isos((u, p), (v, q)):
                        core = frozenset(x for x in psi if psi[x] in tgt)
                        if len(core) == d: Ns.setdefault(core, set()).add((p, q))
                        elif len(core) == d - 1: Ns.setdefault(core | {p}, set()).add((p, q))
            raw = ssqk = degk = prof = 0; rawpq = set()
            def typ(p, q):
                return 'T0' if (p, q) == (v, u) else 'T1' if q == u else 'T2' if p == v else 'T3'
            for N, pq in Ns.items():
                if N == N0: continue
                K = g.copy(); K.remove_edges_from([(u, y) for y in N0]); K.add_edges_from((u, y) for y in N)
                if ckey(K) == cg: continue
                raw += 1; rawpq |= pq
                for ty in {typ(p, q) for (p, q) in pq}: types['raw ' + ty] += 1
                if sum(dd*dd for _, dd in K.degree()) == ssq: ssqk += 1
                if Counter(dict(K.degree()).values()) == degms: degk += 1
                if dsig(K) == sig:
                    prof += 1
                    for ty in {typ(p, q) for (p, q) in pq}: types['profile ' + ty] += 1
            same = v in orb[u]
            tot.update(dict(pairs=1, det=int(raw == 0), swap=int(same), detswap=int(raw == 0 and same),
                            ssq=int(ssqk == 0), deg=int(degk == 0), prof=int(prof == 0)))
            if raw == 0: detpairs.append((u, v))
            if verbose or (raw and not same):
                rows.append(f'  ({u},{v}) sameorbit={int(same)} Ns={len(Ns)} raw={raw} ssq-surv={ssqk} deg-surv={degk} prof-surv={prof} rawpq={sorted(rawpq)[:6]}')
    for r in rows[:40]: print(r)
    if len(rows) > 40: print(f'  ... {len(rows)-40} more rows')
    print(f'  SUMMARY {name}: ordered pairs={tot["pairs"]} same-Aut-orbit pairs={tot["swap"]} TwoCardDet={tot["det"]} '
          f'(of which same-orbit {tot["detswap"]}); no phantom after: sumsq={tot["ssq"]} degree-multiset={tot["deg"]} profile={tot["prof"]}')
    print(f'  phantom types (a phantom N is counted once per type of triple realising it; T0: (p,q)=(v,u), '
          f'T1: q=u, T2: p=v, T3: neither): {dict(sorted(types.items()))}')
    sys.stdout.flush()
    return detpairs

def half(m):
    return mk(2 * m, [(i, m + j) for i in range(m) for j in range(m) if i <= j])

def hz48():
    sys.path.insert(0, os.path.join(HERE, '..', '..', 'r74', 'tw'))
    import chain
    G = chain.hz(4, 8)
    return mk(G.n, G.edges())

if __name__ == '__main__':
    graphs = {
        'W2': lambda: nx.convert_node_labels_to_integers(nx.from_graph6_bytes(b'R?Ku]YiTTIJOe[XkQuBR_ooB?~@eEO')),
        'A': lambda: nx.convert_node_labels_to_integers(nx.from_graph6_bytes(b'Q~~zx{^BwN_^?^?NoB}?^w@~oBw')),
        'K10': lambda: nx.convert_node_labels_to_integers(nx.from_graph6_bytes(b'OQ`@Wys]FByUBK?rWFp`~')),
        'half6': lambda: half(6),
        'half4': lambda: half(4),
        'hz48': hz48,
    }
    for w in sys.argv[1:]:
        if w == '-v': continue
        probe(w, graphs[w](), verbose='-v' in sys.argv)
