#!/usr/bin/env python3
"""Round 85 BLINDLOOP.  Designed ring R5(m): m couples of blind pairs on a closed walk of length 5m of the
matching graph (m = 1 is D5).  The structure is fixed; the seeded draw only chooses free edge classes and
is kept when H1 and the degree window hold.

Group Z3^(2m) = <phi_t, psi_t>, inverted by tau; orbits are points and coordinate lines only:
  i_t = {tau a_t, a_t} + mate f'_t : psi_t-line;      j_t = {tau c_t, c_t} + mate f_t : phi_t-line;
  Y_t, tau Y_t : two phi_t-lines (pairs {y_k, tau y_k} spread over both);
  X_t, tau X_t : two psi_t-lines;   point pair w_t;   `extra` fixed vertices.
Ghat is invariant under the group and tau; G = Ghat with each block i_t j_t replaced by the matching
{a_t c_t, tau a_t tau c_t};  K = G with the block i_0 j_0 swapped.
Walk: i_t - j_t - y_t - w_t - x_{t+1} - i_{t+1}.  Blocks between the m segments other than i_t j_t are
forced to be non-matchings, so that the blocks i_t j_t are pairwise equivalent modulo cuts.
usage: design7.py [m=2] [extra=3] [seeds=300] [outfile] [direct]
With `direct` the pair y_t is matched to x_{t+1} itself (walk of length 4m, share 1/2)."""
import sys, random, itertools
m = int(sys.argv[1]) if len(sys.argv) > 1 else 2
extra = int(sys.argv[2]) if len(sys.argv) > 2 else 3
seeds = int(sys.argv[3]) if len(sys.argv) > 3 else 300
out = sys.argv[4] if len(sys.argv) > 4 else None
P = 1000003
pairs = []; seg = {}
for t in range(m):
    pairs += [(('ta', t), ('a', t)), (('tc', t), ('c', t))]
for t in range(m):
    for k in range(3): pairs.append((('y', t, k), ('ty', t, (-k) % 3)))
    for k in range(3): pairs.append((('x', t, k), ('tx', t, (-k) % 3)))
    pairs.append((('w', t), ('tw', t)))
fixed = [('fp', t) for t in range(m)] + [('f', t) for t in range(m)] + [('e', k) for k in range(extra)]
order = [v for p in pairs for v in p] + fixed
idx = {v: i for i, v in enumerate(order)}; n = len(order)
tau = list(range(n))
for x, y in pairs: tau[idx[x]], tau[idx[y]] = idx[y], idx[x]
def segment(v):   # segment s contains j_s, Y_s, w_s, X_{s+1}, i_{s+1}
    k, t = v[0], v[1]
    if k in ('c', 'tc', 'y', 'ty', 'w', 'tw'): return t
    if k in ('a', 'ta', 'x', 'tx'): return (t - 1) % m
    return None
def perm(fn):
    p = list(range(n))
    for v in order: p[idx[fn(v)]] = p[idx[fn(v)]]; 
    for v in order: p[idx[v]] = idx[fn(v)]
    assert sorted(p) == list(range(n)); return p
def phi(t):
    cyc = {('tc', t): ('c', t), ('c', t): ('f', t), ('f', t): ('tc', t)}
    def fn(v):
        if v in cyc: return cyc[v]
        if v[0] in ('y', 'ty') and v[1] == t: return (v[0], t, (v[2] + 1) % 3)
        return v
    return perm(fn)
def psi(t):
    cyc = {('ta', t): ('a', t), ('a', t): ('fp', t), ('fp', t): ('ta', t)}
    def fn(v):
        if v in cyc: return cyc[v]
        if v[0] in ('x', 'tx') and v[1] == t: return (v[0], t, (v[2] + 1) % 3)
        return v
    return perm(fn)
gens = [phi(t) for t in range(m)] + [psi(t) for t in range(m)] + [tau]
for g in gens[:-1]: assert all(tau[g[tau[g[v]]]] == v for v in range(n)), 'tau does not invert'
par = {}
def find(x):
    while par.setdefault(x, x) != x: par[x] = par[par[x]]; x = par[x]
    return x
def union(a, b):
    a, b = find(a), find(b)
    if a != b: par[a] = b
slot = lambda x, y: (x, y) if x < y else (y, x)
for x, y in itertools.combinations(range(n), 2):
    for g in gens: union(slot(x, y), slot(g[x], g[y]))
couple = {frozenset((min(idx[('a', t)], idx[('ta', t)]), min(idx[('c', t)], idx[('tc', t)]))) for t in range(m)}
if m > 1:
    for (x, tx), (y, ty) in itertools.combinations(pairs, 2):
        x, y = idx[x], idx[y]
        if frozenset((min(x, tau[x]), min(y, tau[y]))) in couple: continue
        if segment(order[x]) != segment(order[y]): union(slot(x, y), slot(x, tau[y]))
force = {}
def need(x, y):
    x, y = idx[x], idx[y]; force[find(slot(x, y))] = 1; force[find(slot(x, tau[y]))] = 0
    assert find(slot(x, y)) != find(slot(x, tau[y])), 'designed matching impossible'
for t in range(m):
    s = (t + 1) % m
    need(('c', t), ('y', t, 1)); need(('x', s, 1), ('a', s))
    if 'direct' in sys.argv: need(('y', t, 1), ('x', s, 1))      # walk i_t - j_t - y_t - x_{t+1} - i_{t+1}: length 4m
    else: need(('y', t, 1), ('w', t)); need(('w', t), ('x', s, 1))
blocks = [(idx[('a', t)], idx[('c', t)]) for t in range(m)]
def draw(seed):
    rng = random.Random(seed); col = dict(force)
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
print('m =', m, ' n =', n, ' pairs =', len(pairs), ' edge classes =', len({find(slot(x, y)) for x, y in itertools.combinations(range(n), 2)}))
best = None
for seed in range(seeds):
    adj = draw(seed); deg = [sum(r) for r in adj]; d = defect(adj)
    if best is None or d < best[0]: best = (d, seed)
    if d == 0 and min(deg) >= 2 and max(deg) <= n - 3:
        txt = f"n {n}\ntau {' '.join(map(str, tau))}\nedges {' '.join(f'{x}-{y}' for x in range(n) for y in range(x + 1, n) if adj[x][y])}\n"
        print('H1 and degree window at seed', seed, ' couples (pair reps):', sorted(tuple(sorted(c)) for c in couple))
        if out: open(out, 'w').write(txt); print('written', out)
        break
else: print('no H1 draw; least defect', best)
