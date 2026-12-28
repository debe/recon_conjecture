#!/usr/bin/env python3
"""r77 PCPOS: the CE(N, C, s) scan of fam_ce.py with a per-member time limit (seconds), so that a
slow member is reported instead of stalling the scan.  Same family, same order, same output line;
members are skipped up to and including `--after C s` if given.  Evidence only.
Usage (repository root): python3 fam_ce_rest.py <r75/rev dir> N limit [--after c1,c2,.. s]"""
import itertools, os, sys, signal, io, contextlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, sys.argv[1])
import networkx as nx
from rev_check import positive
from pcpos_eval import screen, to_g6


class Slow(Exception):
    pass


def on_alarm(*_):
    raise Slow()


def circ(N, C, s):
    G = nx.Graph(); G.add_nodes_from(range(N))
    for a in range(N):
        for c in C:
            G.add_edge(a, (a + c) % N)
    if G.has_edge(0, s): G.remove_edge(0, s)
    else: G.add_edge(0, s)
    return G


N, limit = int(sys.argv[2]), int(sys.argv[3])
after = None
if '--after' in sys.argv:
    i = sys.argv.index('--after')
    after = (tuple(int(x) for x in sys.argv[i + 1].split(',')), int(sys.argv[i + 2]))
signal.signal(signal.SIGALRM, on_alarm)
half = list(range(1, N // 2 + 1))
skipping = after is not None
done = pos = slow = 0
for k in range(1, len(half) + 1):
    for C in itertools.combinations(half, k):
        for s in range(1, N // 2 + 1):
            if skipping:
                if (C, s) == after: skipping = False
                continue
            G = circ(N, C, s)
            stage = 'positive'
            signal.alarm(limit)
            try:
                out, taus = positive(G, 'D')
                if out['ok']:
                    stage = 'screen'
                    with contextlib.redirect_stdout(io.StringIO()):
                        tot, bad = screen(f'CE({N},{C},{s})', G)
                signal.alarm(0)
            except Slow:
                slow += 1
                print(f'CE({N},{C},s={s}) g6={to_g6(G)} TIME LIMIT {limit}s in stage {stage}: NOT EVALUATED')
                sys.stdout.flush()
                continue
            done += 1
            if not out['ok']: continue
            pos += 1
            print(f'CE({N},{C},s={s}) g6={to_g6(G)} |Aut|={out["|Aut|"]} pairs={tot["pairs"]} Det={tot["det"]} '
                  f'OrbP={tot["orbp"]} PCat={tot["pc"]} notPC={tot["pairs"]-tot["pc"]}')
            sys.stdout.flush()
print(f'# N={N}: evaluated {done} members after the skip point, {pos} with the positive conjuncts, {slow} over the time limit')
