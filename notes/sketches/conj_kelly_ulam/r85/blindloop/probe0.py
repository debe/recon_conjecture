import sys, random, itertools
from bl import System, parse_sys, walk_profile
rng = random.Random(1)
lines = [l for l in open(sys.argv[1]) if l.startswith('SYS')]
n, I, F, tau, holes = parse_sys(lines[int(sys.argv[2])])
S = System(n, tau, Q=[(0, 2)])
for u, f in holes: S.hole(u, f)
for i in range(3): S.matching(2 * i, 2 * ((i + 1) % 3))
cl = S.classes()
root = lambda x, y: (S.uf.find(S.slot(x, y)), S.uf.parity(S.slot(x, y)))
ids = {}
def cid(x, y):
    r, p = root(x, y); k = ids.setdefault(r, len(ids)); return f"{k}{'-' if p else '+'}"
print("class of slot, by vertex (rows 0..n-1):")
for x in range(n):
    print(f"{x:2d}: " + ' '.join(f"{cid(x, y):>4}" if x != y else '   .' for y in range(n)))
def cr(E):
    adj = [set() for _ in range(n)]
    for e in E:
        a, b = tuple(e); adj[a].add(b); adj[b].add(a)
    col = [len(adj[v]) for v in range(n)]
    while True:
        sig = [(col[v], tuple(sorted(col[w] for w in adj[v]))) for v in range(n)]
        m = {s: i for i, s in enumerate(sorted(set(sig)))}
        new = [m[s] for s in sig]
        if len(set(new)) == len(set(col)): return new
        col = new
tie = None
for t in range(200):
    E = S.colour(rng); c = cr(E)
    eq = {(x, y) for x in range(n) for y in range(x + 1, n) if c[x] == c[y] and tau[x] != y}
    tie = eq if tie is None else tie & eq
print("forced colour-refinement ties (non-tau):", sorted(tie))
