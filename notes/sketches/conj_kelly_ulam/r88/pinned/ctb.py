"""Round 88 PINNED: the family c = tau b (f : tau b -> a -> b), one twisted block {i,j}, i = {a,u}, j = {b,tau b}.
Lambda = <e,t> acting on Omega (union of transitive Lambda-sets), omega0 in Omega fixed by t (omega0 plays tau b).
W = Omega - omega0, tau = t on W, (b taub), (a u).  f = e o tau on W + b, f(taub) = a, f(a) = b, f(u) = u.
Slot classes: G(x,y) = G(tau x, tau y);  K(x,y) = G(f x, f y) for x,y != u, K = G with block ij swapped.
Random 0/1 on classes; report H1 defect for instances where ij is a genuine matching block and not a bridge of M.
"""
import sys, random, collections, time
from rot3 import closure, gset, orbits_of, comp, adj, h1
from rot3_noniso import bridge

def actions(e, t, kinds):
    d = len(e); El = closure([e, t]); ep = []; tp = []; off = 0
    for kd in kinds:
        pts, act = gset(kd[0], d, El)
        orbs = orbits_of(pts, act, [e, t])
        o = orbs[int(kd[1:]) % len(orbs)] if len(kd) > 1 else orbs[0]
        ix = {x: off+i for i, x in enumerate(o)}
        ep += [ix[act(e, x)] for x in o]; tp += [ix[act(t, x)] for x in o]; off += len(o)
    return ep, tp

def system(ep, tp, w0):
    """vertices: Omega (w0 = tau b), then b, a, u.  returns n, tau, f, class id per slot or None"""
    m = len(ep); b, a, u = m, m+1, m+2; n = m+3; tb = w0
    tau = list(tp) + [tb, u, a]; tau[tb] = b
    f = [0]*n
    for x in range(n):
        if x == u: f[x] = u
        elif x == a: f[x] = b
        elif x == tb: f[x] = a
        else: f[x] = ep[tau[x]]          # x in W + b ; tau x in W + taub = Omega
    if sorted(f) != list(range(n)): return None
    par = list(range(n*n))
    def fnd(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    def uni(p, q):
        p, q = fnd(p), fnd(q)
        if p != q: par[p] = q
    S = lambda x, y: x*n+y if x < y else y*n+x
    I = (a, u); J = (b, tb)
    def tw(x, y):
        if (x in I and y in J): return S(x, tau[y])
        if (x in J and y in I): return S(tau[x], y)
        return S(x, y)
    for x in range(n):
        for y in range(x+1, n):
            uni(S(x, y), S(tau[x], tau[y]))
            if x != u and y != u: uni(S(f[x], f[y]), tw(x, y))
    if fnd(S(a, b)) == fnd(S(a, tb)): return None
    return n, tau, f, fnd, S, (a, u, b, tb)

if __name__ == '__main__':
    d = int(sys.argv[1]); maxord = int(sys.argv[2]); seed = int(sys.argv[3]); secs = float(sys.argv[4]); kindsets = sys.argv[5:]
    rng = random.Random(seed); seen = set(); stat = collections.Counter(); T0 = time.time(); nsys = 0
    while time.time() - T0 < secs:
        e = list(range(d)); rng.shuffle(e); e = tuple(e)
        pts = list(range(d)); rng.shuffle(pts); t = list(range(d)); mm = rng.randint(1, d//2)
        for i in range(mm): t[pts[2*i]] = pts[2*i+1]; t[pts[2*i+1]] = pts[2*i]
        t = tuple(t)
        El = closure([e, t], cap=maxord)
        if El is None: continue
        for ks in kindsets:
            try: ep, tp = actions(e, t, ks.split(','))
            except Exception: continue
            m = len(ep)
            if m > 40: continue
            fixed = [x for x in range(m) if tp[x] == x]
            if not fixed: continue
            for w0 in fixed[:3]:
                sig = (ks, tuple(ep), tuple(tp), w0)
                if sig in seen: continue
                seen.add(sig)
                r = system(ep, tp, w0)
                if r is None: stat['inconsistent'] += 1; continue
                n, tau, f, fnd, S, (a, u, b, tb) = r; nsys += 1
                roots = sorted({fnd(S(x, y)) for x in range(n) for y in range(x+1, n)})
                best = None
                for _ in range(40):
                    p = rng.choice([0.3, 0.5, 0.7]); col = {r_: rng.random() < p for r_ in roots}
                    col[fnd(S(a, b))] = True; col[fnd(S(a, tb))] = False
                    E = [(x, y) for x in range(n) for y in range(x+1, n) if col[fnd(S(x, y))]]
                    M = adj(n, E)
                    if bridge(n, tau, M, a, b): stat['bridge'] += 1; continue
                    rk, no = h1(n, tau, M); stat[('nonbridge', no-rk)] += 1
                    if best is None or no-rk < best[0]: best = (no-rk, n, E, tau, f)
                if best is not None:
                    print('ord', len(El), ks, 'n', n, 'classes', len(roots), 'min defect', best[0], flush=True)
                    if best[0] == 0: print('ZERO', best, flush=True)
    print('systems', nsys, sorted(stat.items(), key=str))
