"""Local search inside the planted GM family (A, B regular inside, half-biregular between, hub uniform on A and on B; K = complement of
the A-B part) for psi irreducible, K not iso G, and FEW WR vertices. args a b h runs seconds"""
import sys, random, time
from multiprocessing import Pool
from family import *
def moves(A, a, b, h, rng):
    B = [set(s) for s in A]; n = a+b+h
    def tog(u, v): B[u] ^= {v}; B[v] ^= {u}
    for _ in range(rng.choice([1, 1, 2, 3])):
        t = rng.random()
        if t < .75 or h == 0:   # 2-switch inside A, inside B, or in A-B: keeps all degrees
            k = rng.random(); P1, P2 = ((range(a),)*2 if k < .3 else (range(a, a+b),)*2 if k < .6 else (range(a), range(a, a+b)))
            for _ in range(60):
                u, w = rng.choice(P1), rng.choice(P1); v, z = rng.choice(P2), rng.choice(P2)
                if len({u, v, w, z}) == 4 and v in B[u] and z in B[w] and z not in B[u] and v not in B[w]:
                    tog(u, v); tog(w, z); tog(u, z); tog(w, v); break
        else:
            u = rng.randrange(a+b, n); k = rng.random()
            if k < .25: [tog(u, i) for i in range(a)]
            elif k < .5: [tog(u, a+i) for i in range(b)]
            elif h > 1:
                v = rng.randrange(a+b, n)
                if v != u: tog(u, v)
    return B
def good(A, n):
    r = info(A, n); return r and r[0] == 'K' and r[5] == 'K!=~G'
def score(A, n):
    # number of vertices where WR certainly holds; undecided ones reported separately
    g, u = cover.wr(A, n); return len(g), len(u)
def run(arg):
    a, b, h, s, T = arg; rng = random.Random(s); n = a+b+h; t0 = time.time(); best = None; A = None; seen = 0
    while A is None and time.time()-t0 < T:
        da = rng.choice([d for d in range(a) if a*d % 2 == 0]); db = rng.choice([d for d in range(b) if b*d % 2 == 0]); M = bireg(a, b, rng)
        E = regular(a, da, rng)+[(a+u, a+v) for u, v in regular(b, db, rng)]+[(i, a+j) for i in range(a) for j in range(b) if M[i][j]]
        for u in range(a+b, n):
            if rng.random() < .5: E += [(u, i) for i in range(a)]
            if rng.random() < .5: E += [(u, a+i) for i in range(b)]
            E += [(u, v) for v in range(a+b, u) if rng.random() < .5]
        C = cover.adj(E, n)
        if good(C, n): A = C
    if A is None: return None
    best = score(A, n)
    while time.time()-t0 < T and best[0] > 0:
        C = moves(A, a, b, h, rng); sc = score(C, n)
        if sc[0] <= best[0]+(rng.random() < .03) and good(C, n): A, best = C, sc; seen += 1
    return best, seen, sorted((u, v) for u in range(n) for v in A[u] if u < v)
if __name__ == '__main__':
    a, b, h, N, T = map(int, sys.argv[1:])
    with Pool(12) as P: R = [r for r in P.imap_unordered(run, [(a, b, h, 77*i+5, T) for i in range(N)]) if r]
    R.sort(key=lambda r: r[0]); print('climb', a, b, h, 'runs', len(R), '(WR vertices, undecided) at end', [r[0] for r in R], 'accepted moves', sum(r[1] for r in R)); print('  best', R[0] if R else None)
