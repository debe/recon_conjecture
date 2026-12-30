"""Non-bridge instances of the 3-cycle family: is colour refinement of G coarser than the tau-orbits?"""
import sys, random, collections
from rot3 import *
def bridge(n, tau, M, a, b):
    """is the M-edge {pair(a), pair(b)} a bridge of the matching graph?  BFS from pair(a) avoiding that edge."""
    reps = sorted({min(v, tau[v]) for v in range(n) if tau[v] != v}); rp = lambda v: min(v, tau[v])
    seen = {rp(a)}; fr = [rp(a)]
    while fr:
        p = fr.pop()
        for q in reps:
            if q in seen: continue
            if {p, q} == {rp(a), rp(b)}: continue
            if M[p][q] != M[p][tau[q]]: seen.add(q); fr.append(q)
    return rp(b) not in seen
def cr(n, M):
    col = [sum(M[x]) for x in range(n)]
    while True:
        sig = [(col[x], tuple(sorted(col[y] for y in range(n) if M[x][y]))) for x in range(n)]
        ids = {s: i for i, s in enumerate(sorted(set(sig)))}
        new = [ids[s] for s in sig]
        if len(set(new)) == len(set(col)): return new
        col = new
d = int(sys.argv[1]); maxord = int(sys.argv[2]); seed = int(sys.argv[3]); kindsets = sys.argv[4:]
rng = random.Random(seed); seen = set(); stat = collections.Counter()
import time; T0=time.time()
for T in range(100000):
    if time.time()-T0 > 80: break
    g = list(range(d)); rng.shuffle(g); g = tuple(g)
    pts = list(range(d)); rng.shuffle(pts); t = list(range(d)); m = rng.randint(1, d//2)
    for i in range(m): t[pts[2*i]] = pts[2*i+1]; t[pts[2*i+1]] = pts[2*i]
    t = tuple(t)
    El = closure([g, t], cap=maxord)
    if El is None: continue
    for ks in kindsets:
        try: D = Design(g, t, ks.split(','))
        except Exception: continue
        if D.dead or D.nW > 60: continue
        sig = (ks, tuple(D.gp), tuple(D.tp))
        if sig in seen: continue
        seen.add(sig); best = None; nb = 0
        for _ in range(80):
            r = D.sample(rng, rng.choice([0.2, 0.5, 0.8]), rng.choice([0.2, 0.5, 0.8]))
            if r is None: continue
            n, tau, f, EG, EK, (a, u, b, bp) = r
            M = adj(n, EG)
            if bridge(n, tau, M, a, b): stat['bridge'] += 1; continue
            nb += 1; rk, no = h1(n, tau, M); ncr = len(set(cr(n, M))); stat[("nonbridge defect", no-rk, "orbits-CRclasses", no-ncr)] += 1
            if best is None or no-rk < best[0]: best = (no-rk, n, sorted(EG), tau, f)
print(sorted(stat.items(), key=str))
