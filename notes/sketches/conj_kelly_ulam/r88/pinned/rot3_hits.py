"""Re-run the H1 hits of rot3.py and test K iso G, card maps at the hole."""
import sys, re, random, itertools, ast
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from rot3 import *
def G_of(n, E, drop=()):
    H = nx.Graph(); H.add_nodes_from(v for v in range(n) if v not in drop)
    H.add_edges_from((x, y) for x, y in E if x not in drop and y not in drop); return H
seen = set(); rng = random.Random(int(sys.argv[2])); tot = 0; noniso = 0
for line in open(sys.argv[1]):
    if not line.startswith('HIT'): continue
    m = re.match(r"HIT g (\(.*?\)) t (\(.*?\)) ord (\d+) (\S+) n (\d+)", line)
    g = ast.literal_eval(m.group(1)); t = ast.literal_eval(m.group(2)); ks = m.group(4)
    if (g, t, ks) in seen: continue
    seen.add((g, t, ks))
    D = Design(g, t, ks.split(','))
    hits = 0
    for _ in range(300):
        r = D.sample(rng, rng.choice([0.3, 0.5, 0.7]), rng.choice([0.3, 0.5, 0.7]))
        if r is None: continue
        n, tau, f, EG, EK, (a, u, b, bp) = r
        rk, no = h1(n, tau, adj(n, EG))
        if rk != no: continue
        hits += 1; tot += 1
        iso = nx.is_isomorphic(G_of(n, EG), G_of(n, EK))
        if not iso:
            noniso += 1
            maps = list(itertools.islice(GraphMatcher(G_of(n, EG, (u,)), G_of(n, EK, (u,))).isomorphisms_iter(), 200))
            pinned = sum(1 for mp in maps if mp[a] == a)
            print('NONISO ord', m.group(3), ks, 'n', n, 'g', g, 't', t, 'maps', len(maps), 'pinned', pinned, flush=True)
            name = f'exotic_{m.group(3)}_{ks.replace(",","")}_n{n}_{noniso}.txt'
            with open(name, 'w') as F:
                F.write(f'n {n}\ntau ' + ' '.join(map(str, tau)) + '\nf ' + ' '.join(map(str, f)) + f'\nhole {u} widow {a} b {b} taub {bp}\n')
                F.write('edges ' + ' '.join(f'{x}-{y}' for x, y in sorted((min(e), max(e)) for e in EG)) + '\n')
                F.write('kedges ' + ' '.join(f'{x}-{y}' for x, y in sorted((min(e), max(e)) for e in EK)) + '\n')
            break
        if hits >= 8: break
    print('ord', m.group(3), ks, 'g', g, 't', t, 'H1 hits', hits, flush=True)
print('total H1 hits', tot, 'noniso', noniso)
