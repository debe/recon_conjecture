"""Design family 'widow to a tau-fixed vertex, with tears': f = hole block x random blocks.
hole block: (a b) or (a b c), b, c tau-fixed.  Blocks: line (j tj x) with x tau-fixed [tear]; inv3 (p1 p2 p3)(tp1 tp3 tp2)
[tear]; eq3 (p1 p2 p3)(tp1 tp2 tp3); pfix (pair fixed pointwise); pswap (f = tau on a pair); fx (fixed point);
fix3 (3-cycle of tau-fixed points); inv2x: (p tp)(...) is pswap.  Not an enumeration of graphs: class systems, sampled.
usage: bfix.py <seed> <tries> <seconds>"""
import sys, random, time
from gensys import search
def build(hole, blocks):
    tau = []; f = []
    def new(k):
        s = len(tau); tau.extend([0]*k); f.extend([0]*k); return list(range(s, s+k))
    def fixpt(): (x,) = new(1); tau[x] = x; return x
    def pair(): p, q = new(2); tau[p] = q; tau[q] = p; return p, q
    def cyc(*c):
        for i, x in enumerate(c): f[x] = c[(i+1) % len(c)]
    a, u = pair(); f[u] = u
    if hole == 'ab': b = fixpt(); cyc(a, b)
    else: b = fixpt(); c = fixpt(); cyc(a, b, c)
    for bl in blocks:
        if bl == 'line': p, q = pair(); x = fixpt(); cyc(p, q, x)
        elif bl == 'inv3':
            P = [pair() for _ in range(3)]; cyc(P[0][0], P[1][0], P[2][0]); cyc(P[0][1], P[2][1], P[1][1])
        elif bl == 'eq3':
            P = [pair() for _ in range(3)]; cyc(P[0][0], P[1][0], P[2][0]); cyc(P[0][1], P[1][1], P[2][1])
        elif bl == 'pfix': p, q = pair(); f[p] = p; f[q] = q
        elif bl == 'pswap': p, q = pair(); cyc(p, q)
        elif bl == 'fx': x = fixpt(); f[x] = x
        elif bl == 'fix3': cyc(fixpt(), fixpt(), fixpt())
        elif bl == 'line2':   # (j tj x)(k tk x') mirrored partner sharing nothing
            p, q = pair(); x = fixpt(); cyc(q, p, x)
    return len(tau), tau, f, u
if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); tries = int(sys.argv[2]); T = float(sys.argv[3]); t0 = time.time()
    kinds = ['line', 'line', 'inv3', 'eq3', 'pfix', 'pswap', 'fx', 'fix3']
    while time.time() - t0 < T:
        hole = rng.choice(['ab', 'abc']); blocks = [rng.choice(kinds) for _ in range(rng.randint(1, 4))]
        if not any(b in ('line', 'inv3') for b in blocks): continue
        n, tau, f, u = build(hole, blocks)
        if n > 20: continue
        nc, stat, res = search(n, tau, f, u, tries, rng)
        a = tau[u]
        print(hole, blocks, 'n', n, 'classes', nc, sorted(stat.items(), key=str), flush=True)
        for (n_, tau_, f_, u_, E) in res:
            A = [[0]*n for _ in range(n)]
            for x, y in E: A[x][y] = A[y][x] = 1
            mt = [j for j in range(n) if j not in (u, a) and tau[j] != j and A[a][j] != A[a][tau[j]]]
            print('EXOTIC? matching neighbours', mt, (n_, tau_, f_, u_, E), flush=True)
