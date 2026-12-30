"""Explicit H1 instance with an unpinned, non-twin card map at a moved hole whose pair has a matching
neighbour (K iso G).  Re-samples H1 hits of rot3.py, prefers both diameters <= 2, writes a witness file in
the r88/mostblind format plus the card map certificate.   usage: unpinned_inst.py <rot3 log> <seed>"""
import sys, re, random, ast, time
from rot3 import *
def diam(A, n):
    best = 0
    for s in range(n):
        dist = {s: 0}; fr = [s]
        while fr:
            nx_ = [v for u in fr for v in range(n) if A[u][v] and v not in dist and not dist.__setitem__(v, dist[u] + 1)]
            fr = nx_
        if len(dist) < n: return 99
        best = max(best, max(dist.values()))
    return best
rng = random.Random(int(sys.argv[2])); seen = set(); best = None; t0 = time.time()
for line in open(sys.argv[1]):
    if not line.startswith('HIT') or time.time() - t0 > 50: continue
    m = re.match(r"HIT g (\(.*?\)) t (\(.*?\)) ord (\d+) (\S+) n (\d+)", line)
    g = ast.literal_eval(m.group(1)); t = ast.literal_eval(m.group(2)); ks = m.group(4)
    if (g, t, ks) in seen: continue
    seen.add((g, t, ks)); D = Design(g, t, ks.split(','))
    for _ in range(200):
        r = D.sample(rng, rng.choice([0.3, 0.5, 0.7]), rng.choice([0.3, 0.5, 0.7]))
        if r is None: continue
        n, tau, f, EG, EK, (a, u, b, bp) = r
        A = adj(n, EG); K = adj(n, EK)
        rk, no = h1(n, tau, A)
        if rk != no: continue
        if all(A[a][z] == A[b][z] for z in range(n) if z not in (a, b, u)): continue      # twin type
        Ac = [[int(x != y and not A[x][y]) for y in range(n)] for x in range(n)]
        d = (diam(A, n), diam(Ac, n))
        key = (max(d) <= 2, -n)
        if best is None or key > best[0]: best = (key, (n, tau, f, EG, EK, a, u, b, bp, d, g, t, ks))
        if key[0]: break
(n, tau, f, EG, EK, a, u, b, bp, d, g, t, ks) = best[1]
A = adj(n, EG); K = adj(n, EK)
rep = [min(v, tau[v]) for v in range(n)]
Q = sorted({(min(rep[x], rep[y]), max(rep[x], rep[y])) for x in range(n) for y in range(n) if K[x][y] != A[x][y]})
print('design g', g, 't', t, ks, 'n', n, 'diam', d, 'hole', u, 'widow', a, 'b', b, 'Q', Q)
with open(f'unpinned_n{n}.txt', 'w') as F:
    F.write(f'n {n}\ntau ' + ' '.join(map(str, tau)) + '\nQ ' + ' '.join(f'{x}-{y}' for x, y in Q) + '\n')
    F.write('edges ' + ' '.join(f'{x}-{y}' for x, y in sorted((min(e), max(e)) for e in EG)) + '\n')
    F.write(f'hole {u}\ncardmap ' + ' '.join(map(str, f)) + '\n')
print('written', f'unpinned_n{n}.txt')
