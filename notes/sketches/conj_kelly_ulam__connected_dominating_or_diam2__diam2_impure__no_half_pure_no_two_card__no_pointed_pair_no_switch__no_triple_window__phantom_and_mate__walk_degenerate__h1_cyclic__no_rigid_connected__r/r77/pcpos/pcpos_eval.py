#!/usr/bin/env python3
"""Round 77 (line PCPOS), evaluator 1: both residual forms per ORDERED pair on explicit graphs.

Evidence only, not a result.  Triple enumeration (r74 `phantom_two_card`, r75 `card_of_triple`):
every K that can violate PC+ or TwoCardDetP at (u, v) is, up to isomorphism, a re-extension
K_N = (G - u) + u~N coming from a triple (p, q, psi), p != u, q != v, psi : G-{u,p} ~ G-{v,q},
N \\ {p} = psi^{-1}(N(q) \\ {v}), |N| = deg u.

Per ordered pair (u, v):
  prof  = number of such N with K_N not~ G and PCprofile G K_N
          (prof = 0  <=>  TwoCardDetP G u v; under H1  <=>  TwoCardOrbP G u v, `detP_iff_orbP`)
  full  = number of those that also pass the card multiplicities on the 2-card class of {u, v}
          (`ptd_iff_mult`) and the 2-card count   (full = 0  <=>  PCat G u v)
Usage (repository root): python3 pcpos_eval.py <r75/rev dir> NAME[=graph6] ... [-v] [--pos]
"""
import itertools, os, sys
from collections import Counter
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, *(['..'] * 5), 'tools', 'search'))
from small_graphs import canon
CAP = 50000


def from_g6(s):
    data = [ord(c) - 63 for c in s]
    n = data[0]
    bits = []
    for d in data[1:]:
        bits += [(d >> i) & 1 for i in (5, 4, 3, 2, 1, 0)]
    G = nx.Graph()
    G.add_nodes_from(range(n))
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                G.add_edge(i, j)
            k += 1
    return G


def to_g6(G):
    return nx.to_graph6_bytes(G, nodes=range(G.number_of_nodes()), header=False).decode().strip()


def dsig(g):
    return Counter((g.degree(x), sum(g.degree(y) for y in g[x])) for x in g)


def minus(g, S):
    h = g.copy(); h.remove_nodes_from(S); return h


def ckey(g):
    return canon(nx.convert_node_labels_to_integers(g))


def has_trade(g, u):
    nb = {g.degree(y) for y in g[u]}
    nn = {g.degree(y) for y in g if y != u and not g.has_edge(u, y)}
    return any(d - 1 in nn for d in nb)


def screen(name, g, verbose=False, pairs=None):
    n = g.number_of_nodes()
    card = {x: ckey(minus(g, [x])) for x in g}
    cardmult = Counter(card.values())
    two = {}
    for a, b in itertools.combinations(range(n), 2):
        two[(a, b)] = two[(b, a)] = ckey(minus(g, [a, b]))
    sig, cg = dsig(g), ckey(g)
    isoc = {}

    def isos(a, b):
        k = (a, b)
        if k not in isoc:
            A, B = minus(g, list(a)), minus(g, list(b))
            isoc[k] = list(itertools.islice(GraphMatcher(A, B).isomorphisms_iter(), CAP + 1))
        return isoc[k]
    tot = Counter(); bad = []; capped = False
    notrade = [u for u in g if not has_trade(g, u)]
    for u in range(n):
        N0 = frozenset(g[u]); d = len(N0)
        for v in range(n):
            if v == u or (pairs and (u, v) not in pairs):
                continue
            X = two[(u, v)]
            cls = [p for p in two if two[p] == X]
            need = {card[r] for (r, s) in cls}
            Ns = {}
            for p in range(n):
                if p == u:
                    continue
                for q in range(n):
                    if q == v or two[(u, p)] != two[(v, q)]:
                        continue
                    tgt = set(g[q]) - {v}
                    L = isos((u, p), (v, q))
                    capped = capped or len(L) > CAP
                    for psi in L:
                        core = frozenset(x for x in psi if psi[x] in tgt)
                        if len(core) == d:
                            Ns.setdefault(core, set()).add((p, q))
                        elif len(core) == d - 1:
                            Ns.setdefault(core | {p}, set()).add((p, q))
            raw = prof = full = 0; ph = []
            for N, pq in Ns.items():
                if N == N0:
                    continue
                K = g.copy(); K.remove_edges_from([(u, y) for y in N0]); K.add_edges_from((u, y) for y in N)
                if ckey(K) == cg:
                    continue
                raw += 1
                if dsig(K) != sig:
                    continue
                prof += 1
                kc = Counter(ckey(minus(K, [x])) for x in K)
                okm = all(kc[t] == cardmult[t] for t in need)
                c2 = sum(1 for a, b in itertools.permutations(range(n), 2) if ckey(minus(K, [a, b])) == X)
                ok2 = c2 == len(cls)
                if okm and ok2:
                    full += 1
                ph.append((sorted(N), sorted(pq)[:4], 'mult ' + ('ok' if okm else 'FAIL'),
                           f'2count {c2} vs {len(cls)}'))
            tot.update(dict(pairs=1, det=int(raw == 0), orbp=int(prof == 0), pc=int(full == 0)))
            if prof:
                bad.append((u, v, raw, prof, full, ph))
            if verbose:
                print(f'  ({u},{v}) class={len(cls)} Ns={len(Ns)} raw={raw} prof={prof} full={full}')
    print(f'== {name}: n={n} m={g.number_of_edges()} g6={to_g6(g)}')
    print(f'   vertices without a trade: {notrade}')
    print(f'   ordered pairs={tot["pairs"]}  TwoCardDet={tot["det"]}  TwoCardDetP(=OrbP under H1)={tot["orbp"]}'
          f'  PCat={tot["pc"]}' + ('  [CAPPED: lower bounds on phantoms]' if capped else ''))
    for (u, v, raw, prof, full, ph) in bad[:60]:
        print(f'   profile phantom at ({u},{v}): raw={raw} prof={prof} full={full}')
        for row in ph[:3]:
            print(f'       N={row[0]} via (p,q) in {row[1]}; {row[2]}; {row[3]}')
    if len(bad) > 60:
        print(f'   ... {len(bad) - 60} more pairs with profile phantoms')
    sys.stdout.flush()
    return tot, bad


def half(m):
    G = nx.Graph(); G.add_nodes_from(range(2 * m))
    G.add_edges_from((i, m + j) for i in range(m) for j in range(m) if i <= j)
    return G


KNOWN = {
    'CE12': 'KqIUVHqMSxHq',
    'CE14': 'MuxpowM@sFWMwM[F?',
    'hz48': 'S?bFFb~?F`}A{D{F]BW^wBv_NTg]do]ek',
    'TW4': 'PQYWOKB?~~~~roro}]^feKK{',
    'K10': 'OQ`@Wys]FByUBK?rWFp`~',
    'A': 'Q~~zx{^BwN_^?^?NoB}?^w@~oBw',
    'DS8': 'Urh^xfKNMB}NoU{v`}ny|o\\BMa}?`pyBGANxoFJ?',
    'W2': 'R?Ku]YiTTIJOe[XkQuBR_ooB?~@eEO',
}

if __name__ == '__main__':
    REV = sys.argv[1]
    sys.path.insert(0, REV)
    args = [a for a in sys.argv[2:] if not a.startswith('-')]
    for a in args:
        if '=' in a:
            name, s = a.split('=', 1); G = from_g6(s)
        elif a.startswith('half'):
            name, G = a, half(int(a[4:]))
        else:
            name, G = a, from_g6(KNOWN[a])
        if '--pos' in sys.argv:
            from rev_check import positive
            out, taus = positive(G, 'E' if name.startswith('half') else 'D')
            print(name, 'positive conjuncts:', out, 'H1 involutions:', taus)
        screen(name, G, verbose='-v' in sys.argv)
