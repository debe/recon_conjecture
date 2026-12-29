# R83 S3: all "defect signatures" of card systems in the automorphism group of the complete
# binary tree of depth k (default 3).  Signature = for every hole z the set of levels j at which
# the card map of z has a defect (level j: pairs {z, u} whose smallest common block has 2^j leaves).
# Normal form f_0 = id, K = G off the star of 0.  Enumerated by SAT with blocking clauses.
import sys, itertools, collections
from pysat.solvers import Cadical153
k = int(sys.argv[1]) if len(sys.argv) > 1 else 3
n = 2 ** k
bits = lambda u: tuple((u >> (k - 1 - i)) & 1 for i in range(k))
unb = lambda b: sum(x << (k - 1 - i) for i, x in enumerate(b))
nodes = [p for d in range(k) for p in itertools.product((0, 1), repeat=d)]
nid = {p: i for i, p in enumerate(nodes)}
nv = 0
def new():
    global nv; nv += 1; return nv
Gv = {(u, v): new() for u in range(n) for v in range(u + 1, n)}
Kv = {(u, v): (new() if u == 0 else Gv[(u, v)]) for u in range(n) for v in range(u + 1, n)}
gv = lambda u, v: Gv[(min(u, v), max(u, v))]
kv = lambda u, v: Kv[(min(u, v), max(u, v))]
pv = [[new() for _ in nodes] for _ in range(n)]
cl = []
def images(us):
    nds = []
    for u in us:
        for d in range(k):
            x = nid[bits(u)[:d]]
            if x not in nds: nds.append(x)
    for vals in itertools.product((0, 1), repeat=len(nds)):
        val = dict(zip(nds, vals))
        yield [unb(tuple(b ^ val[nid[bits(u)[:d]]] for d, b in enumerate(bits(u)))) for u in us], list(val.items())
neg = lambda z, a: [(-pv[z][x] if b else pv[z][x]) for x, b in a]
def level(u, v):
    j = 0
    while u != v: u >>= 1; v >>= 1; j += 1
    return j
for x in range(len(nodes)): cl.append([-pv[0][x]])
for z in range(1, n):
    for u in range(n):
        for v in range(u + 1, n):
            if z in (u, v): continue
            for (y, y2), a in images([u, v]):
                p, q = gv(u, v), kv(y, y2)
                if p != q: cl.append(neg(z, a) + [-p, q]); cl.append(neg(z, a) + [p, -q])
for z in range(n):
    for w in range(z + 1, n):
        for (yz,), az in images([z]):
            for (yw,), aw in images([w]):
                if yz == yw: cl.append(neg(z, az) + neg(w, aw))
L = {}
for z in range(n):
    ev = {}
    for u in range(n):
        if u == z: continue
        e = new(); ev[u] = e
        for (y, y2), a in images([z, u]):
            c = neg(z, a); p, q = gv(z, u), kv(y, y2)
            if p == q: cl.append(c + [-e])
            else:
                cl += [c + [-e, p, q], c + [-e, -p, -q], c + [e, -p, q], c + [e, p, -q]]
    for j in range(1, k + 1):
        l = new(); L[(z, j)] = l
        us = [u for u in ev if level(z, u) == j]
        cl.append([-l] + [ev[u] for u in us])
        for u in us: cl.append([l, -ev[u]])
s = Cadical153(bootstrap_with=cl)
keys = sorted(L)
sigs = collections.Counter()
while s.solve():
    m = set(x for x in s.get_model() if x > 0)
    sig = tuple(tuple(j for j in range(1, k + 1) if L[(z, j)] in m) for z in range(n))
    sigs[sig] += 1
    s.add_clause([(-L[key] if L[key] in m else L[key]) for key in keys])
print('depth', k, 'number of signatures (normal form, hole 0 = identity map):', len(sigs))
byshape = collections.Counter()
for sig in sigs:
    half = n // 2
    a = tuple(sorted(sig[:half])); b = tuple(sorted(sig[half:]))
    byshape[tuple(sorted([a, b]))] += 1
print('levels with a defect per hole, sorted inside each half, halves unordered : count')
for sh, c in sorted(byshape.items(), key=lambda t: (-sum(len(x) > 0 for h in t[0] for x in h), t)):
    print('  ', sh, ':', c)
mx = max(sum(len(x) > 0 for x in sig) for sig in sigs)
print('maximal number of holes with a defect:', mx)
for sig in sorted(sigs):
    if sum(len(x) > 0 for x in sig) == mx: print('  max:', sig)
