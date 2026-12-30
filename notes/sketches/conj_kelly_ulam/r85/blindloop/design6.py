#!/usr/bin/env python3
"""Round 85 BLINDLOOP.  Designed ring R(m): m couples of blind pairs on a closed walk of length 3m of the
matching graph (share 2/3).  Not a search over graphs: the structure is fixed, the seeded draw only
chooses the free edge classes and is kept when H1 and the degree window hold.

Group Z3^(2m) = <phi_t, psi_t : t < m>, inverted by tau.  Orbits:
  i_t = {tau a_t, a_t} with mate f'_t : a psi_t-line;   j_t = {tau c_t, c_t} with mate f_t : a phi_t-line;
  Omega_t = Z3 x Z3 with phi_t acting on the first and psi_{t+1} on the second coordinate (tau = negation):
            origin fixed, four pairs;  the pairs with both coordinates nonzero see j_t and i_{t+1};
  `extra` fixed vertices.
Ghat is invariant under the whole group and tau; G = Ghat with every block i_t j_t replaced by the matching
{a_t c_t, tau a_t tau c_t}.  K = G with the block i_0 j_0 swapped.
Closed walk: i_0 j_0 r_0 i_1 j_1 r_1 ... (r_t a pair of Omega_t).
usage: design6.py [m=2] [extra=3] [seeds=300] [outfile]"""
import sys, random, itertools
m = int(sys.argv[1]) if len(sys.argv) > 1 else 2
extra = int(sys.argv[2]) if len(sys.argv) > 2 else 3
seeds = int(sys.argv[3]) if len(sys.argv) > 3 else 300
out = sys.argv[4] if len(sys.argv) > 4 else None
P = 1000003
names = []; tau_name = {}
def add(v, tv=None): names.append(v); tau_name[v] = tv if tv is not None else v
pairs = []
for t in range(m):
    pairs += [(('ta', t), ('a', t)), (('tc', t), ('c', t))]
for t in range(m):
    for v in [(1, 0), (0, 1), (1, 1), (1, 2)]:
        pairs.append((('om', t) + v, ('om', t) + ((-v[0]) % 3, (-v[1]) % 3)))
fixed = [('fp', t) for t in range(m)] + [('f', t) for t in range(m)] + [('om', t, 0, 0) for t in range(m)] + [('e', k) for k in range(extra)]
order = [v for p in pairs for v in p] + fixed
idx = {v: i for i, v in enumerate(order)}; n = len(order)
tau = list(range(n))
for x, y in pairs: tau[idx[x]], tau[idx[y]] = idx[y], idx[x]
def perm(fn):
    p = list(range(n))
    for v in order: p[idx[v]] = idx[fn(v)]
    assert sorted(p) == list(range(n)); return p
def phi(t):
    cyc = {('tc', t): ('c', t), ('c', t): ('f', t), ('f', t): ('tc', t)}
    def fn(v):
        if v in cyc: return cyc[v]
        if v[0] == 'om' and v[1] == t: return ('om', t, (v[2] + 1) % 3, v[3])
        return v
    return perm(fn)
def psi(t):
    cyc = {('ta', t): ('a', t), ('a', t): ('fp', t), ('fp', t): ('ta', t)}
    def fn(v):
        if v in cyc: return cyc[v]
        if v[0] == 'om' and (v[1] + 1) % m == t: return ('om', v[1], v[2], (v[3] + 1) % 3)
        return v
    return perm(fn)
gens = [phi(t) for t in range(m)] + [psi(t) for t in range(m)] + [tau]
for g in gens[:-1]: assert all(tau[g[tau[g[v]]]] == v for v in range(n)), 'tau does not invert'
par = {}
def find(x):
    while par.setdefault(x, x) != x: par[x] = par[par[x]]; x = par[x]
    return x
slot = lambda x, y: (x, y) if x < y else (y, x)
for x, y in itertools.combinations(range(n), 2):
    for g in gens:
        a, b = find(slot(x, y)), find(slot(g[x], g[y]))
        if a != b: par[a] = b
blocks = [(idx[('a', t)], idx[('c', t)]) for t in range(m)]
def draw(seed):
    rng = random.Random(seed); col = {}
    adj = [[0] * n for _ in range(n)]
    for x, y in itertools.combinations(range(n), 2):
        r = find((x, y))
        if r not in col: col[r] = rng.randrange(2)
        adj[x][y] = adj[y][x] = col[r]
    for a, c in blocks:
        for x, y, v in [(a, c, 1), (tau[a], tau[c], 1), (a, tau[c], 0), (tau[a], c, 0)]: adj[x][y] = adj[y][x] = v
    return adj
def rank_mod(rows):
    rows = [r[:] for r in rows]; rk = 0
    for c in range(len(rows[0])):
        p = next((i for i in range(rk, len(rows)) if rows[i][c] % P), None)
        if p is None: continue
        rows[rk], rows[p] = rows[p], rows[rk]; iv = pow(rows[rk][c], P - 2, P)
        for i in range(rk + 1, len(rows)):
            if rows[i][c] % P:
                f = rows[i][c] * iv % P; rows[i] = [(x - f * y) % P for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk
def defect(adj):
    orbs = sorted({min(v, tau[v]) for v in range(n)}); rows = []; w = [1] * n
    for _ in range(len(orbs)):
        rows.append([w[o] % P for o in orbs]); w = [sum(w[q] for q in range(n) if adj[p][q]) % P for p in range(n)]
    deg = [sum(r) for r in adj]
    for d in set(deg): rows.append([int(deg[o] == d) for o in orbs])
    return len(orbs) - rank_mod(rows)
print('m =', m, ' n =', n, ' pairs =', len(pairs), ' free classes =', len({find(slot(x, y)) for x, y in itertools.combinations(range(n), 2)}))
best = None
for seed in range(seeds):
    adj = draw(seed); deg = [sum(r) for r in adj]
    # the designed matchings must be present: j_t - r_t and r_t - i_{t+1}
    r = [idx[('om', t, 1, 1)] for t in range(m)]
    ok = all(adj[idx[('c', t)]][r[t]] != adj[idx[('tc', t)]][r[t]] and
             adj[idx[('a', (t + 1) % m)]][r[t]] != adj[idx[('ta', (t + 1) % m)]][r[t]] for t in range(m))
    if not ok: continue
    d = defect(adj)
    if best is None or d < best[0]: best = (d, seed)
    if d == 0 and min(deg) >= 2 and max(deg) <= n - 3:
        txt = f"n {n}\ntau {' '.join(map(str, tau))}\nedges {' '.join(f'{x}-{y}' for x in range(n) for y in range(x + 1, n) if adj[x][y])}\n"
        print('H1 and degree window at seed', seed, ' twisted block reps:', idx[('ta', 0)], idx[('tc', 0)],
              ' walk:', [min(idx[('a', t)], idx[('ta', t)]) for t in range(m)], [min(idx[('c', t)], idx[('tc', t)]) for t in range(m)], [min(x, tau[x]) for x in r])
        if out: open(out, 'w').write(txt); print('written', out)
        break
else: print('no H1 draw; least defect', best)
