#!/usr/bin/env python3
"""Round 74 (line PCPLUS) sanity probe.  Explicit archived witnesses only; evidence, not a result.

For a pair (u, v) every graph K that meets the PC+ hypotheses is, up to isomorphism, a one-vertex
extension K_N = (G - u) + u~N, and it has a card K_N - p ~ G - v at some p != u (r74 handoff, compiled
lemmas `pcat_of_pin`, `phantom_two_card`).  Such K_N are exactly the triples (p, q, psi) with
psi : G - {u,p} ~ G - {v,q}, N \\ {p} = psi^{-1}(N(q) \\ {v}).  This script ENUMERATES the triples (no
subset enumeration), and reports per pair:
  triples      number of (p, q, psi) (psi capped per (p, q) at CAP)
  Ns           distinct candidate N with |N| = deg u
  tame         1 iff every triple has psi^{-1}(N(q)) = N(u) \\ {p} on V \\ {u,p}  (the Lean `TwoCardTame G u v`)
  exact        N = N(u)          (K_N = G)
  iso          N != N(u), K_N ~ G
  raw          K_N not~ G  (two-card phantoms; raw = 0 iff `TwoCardDet G u v`, i.e. the two
               degree-associated cards at u, v determine G)
  prof         raw phantoms with G's (degree, neighbour-degree-sum) multiset
  full         raw phantoms passing profile + card multiplicities on the 2-card class + 2-card count
                (= phantoms in the sense of C11; PC+ holds at the pair iff full = 0)
Usage: python3 pin_probe.py [G9] [G10] [W1] [W2] [A] [W6]
"""
import itertools, os, sys
from collections import Counter
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, *(['..'] * 5), 'tools', 'search'))
from small_graphs import canon
CAP = 4000


def mk(n, edges):
    g = nx.Graph(); g.add_nodes_from(range(n)); g.add_edges_from(edges); return g


def dsig(g):
    return Counter((g.degree(x), sum(g.degree(y) for y in g[x])) for x in g)


def minus(g, S):
    h = g.copy(); h.remove_nodes_from(S); return h


def ckey(g):
    return canon(nx.convert_node_labels_to_integers(g))


def probe(name, g, pairs=None, verbose=True):
    n = g.number_of_nodes()
    card = {x: ckey(minus(g, [x])) for x in g}
    cardmult = Counter(card.values())
    two = {}
    for a, b in itertools.combinations(range(n), 2):
        two[(a, b)] = two[(b, a)] = ckey(minus(g, [a, b]))
    sig, cg = dsig(g), ckey(g)
    auts = list(itertools.islice(GraphMatcher(g, g).isomorphisms_iter(), 5000))
    print(f'== {name}: n={n}, m={g.number_of_edges()}, |Aut G|={len(auts)}'
          f', diam={nx.diameter(g) if nx.is_connected(g) else None}')
    tot = Counter()
    pairs = pairs or list(itertools.combinations(range(n), 2))
    good, exactpairs = [], []
    for (u, v) in pairs:
        N0 = frozenset(g[u]); d = len(N0)
        X = two[(u, v)]
        cls = [p for p in two if two[p] == X]
        need = {card[r] for (r, s) in cls}
        Ns, ntr, capped, tame = set(), 0, False, True
        for p in range(n):
            if p == u: continue
            for q in range(n):
                if q == v or two[(u, p)] != two[(v, q)]: continue
                A, B = minus(g, [u, p]), minus(g, [v, q])
                tgt = set(g[q]) - {v}
                cnt = 0
                for psi in GraphMatcher(A, B).isomorphisms_iter():
                    cnt += 1
                    if cnt > CAP: capped = True; break
                    core = frozenset(x for x in A if psi[x] in tgt)
                    tame = tame and core == N0 - {p}
                    if len(core) == d: Ns.add(core)
                    elif len(core) == d - 1: Ns.add(core | {p})
                ntr += min(cnt, CAP)
        exact = int(N0 in Ns); iso = raw = prof = full = 0
        fullN = []
        for N in Ns:
            if N == N0: continue
            K = g.copy(); K.remove_edges_from([(u, y) for y in N0]); K.add_edges_from((u, y) for y in N)
            if ckey(K) == cg: iso += 1; continue
            raw += 1
            if dsig(K) != sig: continue
            prof += 1
            kc = Counter(ckey(minus(K, [x])) for x in K)
            if any(kc[t] != cardmult[t] for t in need): continue
            c2 = sum(1 for a, b in itertools.permutations(range(n), 2) if ckey(minus(K, [a, b])) == X)
            if c2 != len(cls): continue
            full += 1; fullN.append(sorted(N))
        tot.update(dict(pairs=1, tame=int(tame), exactonly=int(iso == 0 and raw == 0), noraw=int(raw == 0),
                        noprof=int(prof == 0), pc=int(full == 0)))
        if full == 0: good.append((u, v))
        if verbose:
            print(f'  ({u},{v}) class={len(cls)} triples={ntr}{"+" if capped else ""} Ns={len(Ns)} exact={exact} '
                  f'iso={iso} raw={raw} prof={prof} full={full} tame={int(tame)}' + (f' PHANTOM N={fullN[0]}' if fullN else ''))
        sys.stdout.flush()
    print(f'  SUMMARY {name}: pairs={tot["pairs"]}  TwoCardTame={tot["tame"]}  only-exact(K=G)={tot["exactonly"]}  no-raw-phantom={tot["noraw"]}'
          f'  no-profile-phantom={tot["noprof"]}  PC+ holds={tot["pc"]}')


if __name__ == '__main__':
    G9 = mk(9, [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5)] + [(8, i) for i in range(6)]
            + [(6, 1), (6, 4), (6, 5), (7, 0), (7, 3), (7, 5)])
    X1 = [(0, 1), (0, 2), (1, 2), (1, 3), (3, 4), (2, 5)]
    graphs = {
        'G9': lambda: G9,
        'G10': lambda: nx.convert_node_labels_to_integers(nx.from_graph6_bytes(b'I{OaSf{Fo')),
        'W1': lambda: mk(12, [(2 * i + e, 2 * j + (e ^ 1)) for (i, j) in X1 for e in (0, 1)]),
        'W2': lambda: nx.convert_node_labels_to_integers(nx.from_graph6_bytes(b'R?Ku]YiTTIJOe[XkQuBR_ooB?~@eEO')),
        'A': lambda: nx.convert_node_labels_to_integers(nx.from_graph6_bytes(b'Q~~zx{^BwN_^?^?NoB}?^w@~oBw')),
    }
    def w6():
        import ast
        src = open(os.path.join(HERE, '..', '..', 'r57', 'cardsign', 'witness_w6.py')).read()
        ns = {}
        for node in ast.parse(src).body:
            if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name) and node.targets[0].id in ('n', 'EDGES'):
                ns[node.targets[0].id] = ast.literal_eval(node.value)
        return mk(ns['n'], ns['EDGES'])
    graphs['W6'] = w6
    verbose = '-q' not in sys.argv
    for w in [a for a in sys.argv[1:] if a != '-q'] or ['G9', 'G10', 'W1']:
        probe(w, graphs[w](), verbose=verbose)
