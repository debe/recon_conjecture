#!/usr/bin/env python3
"""r77 PCPOS: ONE designed family (parameter scan inside it, not a search over graphs):
self-complementary graphs with a complementing permutation sigma of cycle type (4^k), n = 4k.
Design reasons (handoff section 3): tau = sigma^2 is a fixed-point-free involutive automorphism;
PC+ at a pair is invariant under complementation, so sigma identifies pair types in fours; the
tau-orbits of a 4-cycle have degrees d, n-1-d, so with distinct degrees on distinct cycles the
degree classes are the tau-orbits and integral H1 holds for free.
Members are indexed by one bit per sigma-orbit of unordered pairs.
Usage (repository root): python3 fam_sc.py <r75/rev dir> k [all|bits...]"""
import itertools, os, sys, io, contextlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, sys.argv[1])
import networkx as nx
from rev_check import positive
from pcpos_eval import screen, to_g6, ckey

def orbits(k):
    n = 4 * k
    sig = lambda x: 4 * (x // 4) + (x % 4 + 1) % 4
    seen, orbs = set(), []
    for a, b in itertools.combinations(range(n), 2):
        e = frozenset((a, b))
        if e in seen: continue
        o, f = [], e
        while f not in o:
            o.append(f); f = frozenset(sig(x) for x in f)
        seen |= set(o); orbs.append(o)
    return n, orbs

def member(k, bits):
    n, orbs = orbits(k)
    G = nx.Graph(); G.add_nodes_from(range(n))
    for o, b in zip(orbs, bits):
        for i, e in enumerate(o):
            if i % 2 == b: G.add_edge(*tuple(e))
    return G

if __name__ == '__main__':
    k = int(sys.argv[2])
    n, orbs = orbits(k)
    if sys.argv[3] == 'all':
        todo = itertools.product((0, 1), repeat=len(orbs))
    else:
        todo = [tuple(int(c) for c in s) for s in sys.argv[3:]]
    seen = set()
    for bits in todo:
        G = member(k, bits)
        key = ckey(G)
        if key in seen: continue
        seen.add(key)
        out, taus = positive(G, 'D')
        tag = ''.join(map(str, bits))
        if not out['ok']:
            print(f'SC({n}) bits={tag} g6={to_g6(G)} degs={sorted(d for _, d in G.degree())} not PosD: '
                  + ' '.join(f'{a}={out[a]}' for a in ('C2', 'C15', 'C16', '|Aut|')))
            continue
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            tot, bad = screen('sc', G)
        print(f'SC({n}) bits={tag} g6={to_g6(G)} degs={sorted(d for _, d in G.degree())} PosD |Aut|={out["|Aut|"]} '
              f'pairs={tot["pairs"]} Det={tot["det"]} OrbP={tot["orbp"]} PCat={tot["pc"]} notPC={tot["pairs"]-tot["pc"]}')
        sys.stdout.flush()
    print('iso classes in family:', len(seen))
