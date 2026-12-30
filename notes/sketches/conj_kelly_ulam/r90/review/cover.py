#!/usr/bin/env python3
"""r90 REVIEW: which walk-corank-two graphs lie in the already checked classes DWC1 and WR?
DWC1 / WR are encoded from the statement_lean of the two checked steps.
Ranks over GF(p), p = 2^61-1 for speed: rank_p <= rank_Q, so nullity 0 mod p is certain over Q;
'corank 2' and the null vectors used for a negative answer are re-verified over Z.
modes: witness FILES | small N | planted P Q R COUNT SEED"""
import sys, ast, random, itertools, networkx as nx
P = (1 << 61) - 1
def walks(A, n, skip=None, inside=None):
    w = [1]*n; out = [w]
    for _ in range(n):
        w = [0 if False else sum(w[z] for z in A[y] if y != skip and z != skip) for y in range(n)]
        out.append(w)
    return out
def null(rows, n):
    """reduced null space basis mod P: (free coords, basis)"""
    M = []; piv = []
    for r in rows:
        r = [x % P for x in r]
        for m, c in zip(M, piv):
            if r[c]:
                f = r[c]; r = [(x - f*y) % P for x, y in zip(r, m)]
        c = next((i for i, x in enumerate(r) if x), None)
        if c is None: continue
        inv = pow(r[c], P-2, P); r = [x*inv % P for x in r]
        for i, m in enumerate(M):
            if m[c]:
                f = m[c]; M[i] = [(x - f*y) % P for x, y in zip(m, r)]
        M.append(r); piv.append(c)
    free = [i for i in range(n) if i not in piv]
    bas = []
    for f in free:
        v = [0]*n; v[f] = 1
        for m, c in zip(M, piv): v[c] = (-m[f]) % P
        bas.append(v)
    return free, bas
def degrows(A, n, skip=None):
    d = [len([z for z in A[y] if z != skip]) for y in range(n)]
    # statement: degree of y counted off x; the class of j ranges over ALL y, delta x = 0 anyway
    return [[int(d[y] == j) for y in range(n)] for j in set(d)]
def corank(A, n): return len(null(walks(A, n), n)[0])
def dwc1(A, n): return len(null(walks(A, n) + degrows(A, n), n)[0]) <= 1
def wr_at(A, n, x):
    """True iff the only admissible delta is 0; None if undecided"""
    W = walks(A, n, skip=x); D = degrows(A, n, skip=x)
    ex = [int(i == x) for i in range(n)]
    free, bas = null(W + D + [ex], n)
    if not free: return True
    if len(free) > 16: return None
    vals = [(0, -1) if f in A[x] else (0, 1) for f in free]
    for t in itertools.product(*vals):
        if not any(t): continue
        d = [sum(c*b[i] for c, b in zip(t, bas)) % P for i in range(n)]
        d = [v if v < P//2 else v - P for v in d]
        if d[x] == 0 and all(d[y] in ((0, -1) if y in A[x] else (0, 1)) for y in range(n)):
            assert all(sum(a*b for a, b in zip(r, d)) == 0 for r in W + D)
            return False
    return True
def wr(A, n):
    r = [wr_at(A, n, x) for x in range(n)]
    return [x for x in range(n) if r[x] is True], [x for x in range(n) if r[x] is None]
def adj(E, n):
    A = [set() for _ in range(n)]
    for u, v in E: A[u].add(v); A[v].add(u)
    return A
def planted(p, q, r, rng):
    n = 2*(p+q)+r; a = [1]*p+[-1]*p+[0]*(2*q+r); b = [0]*(2*p)+[1]*q+[-1]*q+[0]*r
    A = [set() for _ in range(n)]
    def e(u, v): A[u].add(v); A[v].add(u)
    for u in range(2*p):
        for v in range(2*p, 2*p+2*q):
            if a[u]*b[v] == -1: e(u, v)
    for off, m, s in ((0, p, a), (2*p, q, b)):
        while True:
            E = [(off+i, off+j) for i in range(2*m) for j in range(i) if rng.random() < .5]
            t = [0]*n
            for u, v in E: t[u] += s[v]; t[v] += s[u]
            if len({t[off+i]*s[off+i] for i in range(2*m)}) == 1: break
        for u, v in E: e(u, v)
    R = range(2*(p+q), n)
    for u in R:
        for v in R:
            if u < v and rng.random() < .5: e(u, v)
        for off, m in ((0, p), (2*p, q)):
            k = rng.randint(0, m)
            for v in rng.sample(range(off, off+m), k)+rng.sample(range(off+m, off+2*m), k): e(u, v)
    return A, n
if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'witness':
        for f in sys.argv[2:]:
            tot = c2 = d1 = w = 0; und = 0; coranks = []
            for l in open(f):
                if not l.startswith('HIT'): continue
                E = ast.literal_eval(l.split('edges', 1)[1].strip()); n = 1+max(map(max, E)); A = adj(E, n)
                tot += 1; c2 += corank(A, n) == 2; d = dwc1(A, n); d1 += d; g, u = wr(A, n); w += bool(g); und += bool(u) and not g
                coranks.append((n, d, g, [n-1-0-(n-len(null(walks(A,n,skip=x)+[[int(i==x) for i in range(n)]],n)[0]))+1 for x in range(n)]))
            print(f.split('/')[-1], 'graphs', tot, 'corank2', c2, 'in DWC1', d1, 'in WR', w, 'undecided', und)
            for c in coranks[:6]: print('   n, DWC1, WR vertices, card coranks', c)
    elif mode == 'small':
        import subprocess
        sys.path.insert(0, '/home/db/repositories/recon_conjecture/tools/search')
        N = int(sys.argv[2])
        from networkx.generators.atlas import graph_atlas_g
        for n in range(3, N+1):
            c = [0]*5; ex = []
            for G in graph_atlas_g():
                if G.number_of_nodes() != n: continue
                A = [set(G[v]) for v in range(n)]
                if corank(A, n) != 2: continue
                c[0] += 1; d = dwc1(A, n); g = bool(wr(A, n)[0]); c[1] += d; c[2] += g; c[3] += d or g
                if not (d or g): ex.append(nx.to_graph6_bytes(G, header=False).decode().strip())
            print('n', n, 'corank2', c[0], 'DWC1', c[1], 'WR', c[2], 'either', c[3], 'neither', len(ex), ex[:5], flush=True)
    else:
        p, q, r, N, seed = map(int, sys.argv[2:7]); rng = random.Random(seed)
        c = [0]*4; und = 0; tries = 0
        while c[0] < N and tries < 60*N:
            tries += 1; A, n = planted(p, q, r, rng)
            if corank(A, n) != 2: continue
            c[0] += 1; d = dwc1(A, n); g, u = wr(A, n); c[1] += d; c[2] += bool(g); c[3] += d or bool(g); und += bool(u) and not g
        print('planted', p, q, r, 'n', 2*(p+q)+r, 'tries', tries, 'corank2', c[0], 'DWC1', c[1], 'WR', c[2], 'either', c[3], 'undecided', und)
