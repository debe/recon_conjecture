# T5. Coloured (several graphs at once) single-structure test on 4 points with the group D4
# (blocks {0,1},{2,3}) and on 4 points with r = 2, 3 simultaneous graphs:
# is there a tuple X = (X_1..X_r) such that every hole has a tree map g that is a card map for
# all X_i at once and defective for at least one, with z -> g(z) bijective?
import itertools
N = 4
blocks = [(0,1),(2,3)]
blk = {v: i for i, b in enumerate(blocks) for v in b}
A = [p for p in itertools.permutations(range(N)) if all(blk[p[b[0]]] == blk[p[b[1]]] for b in blocks)]
pairs = list(itertools.combinations(range(N), 2))
pi = {q: i for i, q in enumerate(pairs)}
star = [sum(1 << pi[q] for q in pairs if y in q) for y in range(N)]
def img(p, X):
    r = 0
    for i, (u, v) in enumerate(pairs):
        if X >> i & 1:
            r |= 1 << pi[tuple(sorted((p[u], p[v])))]
    return r
IM = {p: [img(p, X) for X in range(1 << len(pairs))] for p in A}
def pm(R):
    return any(all(s[z] in R[z] for z in range(N)) for s in itertools.permutations(range(N)))
for r in (1, 2, 3):
    alive = 0; allcap = 0; best = 0
    for Xs in itertools.product(range(1 << len(pairs)), repeat=r):
        R = [set() for _ in range(N)]
        for p in A:
            ds = [IM[p][X] ^ X for X in Xs]
            if not any(ds): continue
            tot = 0
            for d in ds: tot |= d
            for y in range(N):
                if not (tot & ~star[y]):
                    R[p.index(y)].add(y); break
        nc = sum(1 for z in range(N) if R[z]); best = max(best, nc)
        if nc == N:
            allcap += 1
            if pm(R): alive += 1
    print('D4 on 4 points, r =', r, 'graphs at once: max capable', best, '; all capable', allcap, '; alive', alive)
