# T6. Kill test of the paper lemma "a system that uses n distinct maps from a group A of order n
# (n >= 5, z -> f_z(z) bijective) is tame": for every bijection z -> f_z from V onto A with
# z -> f_z(z) bijective, compute the classes of the pair moves p_0 ~ f_z(p)_1 (z not in p) and test
# whether every star pair {z,u}_0 lies in the class of f_z{z,u}_1.
import itertools, sys
def closure(gens, n):
    idt = tuple(range(n)); S = {idt}; frontier = [idt]
    while frontier:
        new = []
        for p in frontier:
            for g in gens:
                q = tuple(g[p[i]] for i in range(n))
                if q not in S: S.add(q); new.append(q)
        frontier = new
    return sorted(S)
def test(name, n, gens):
    A = closure(gens, n)
    assert len(A) == n, (name, len(A))
    pairs = list(itertools.combinations(range(n), 2)); pi = {q: i for i, q in enumerate(pairs)}
    m = len(pairs); systems = 0; nontame = 0
    for perm in itertools.permutations(range(n)):
        F = [A[perm[z]] for z in range(n)]
        if len({F[z][z] for z in range(n)}) != n: continue
        systems += 1
        par = list(range(2 * m))
        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]; x = par[x]
            return x
        for z in range(n):
            fz = F[z]
            for (u, v) in pairs:
                if z != u and z != v:
                    a = find(pi[(u, v)]); b = find(m + pi[tuple(sorted((fz[u], fz[v])))])
                    if a != b: par[a] = b
        bad = False
        for z in range(n):
            fz = F[z]
            for u in range(n):
                if u != z:
                    if find(pi[tuple(sorted((z, u)))]) != find(m + pi[tuple(sorted((fz[z], fz[u])))]):
                        bad = True; break
            if bad: break
        nontame += bad
    print(f'{name}: n = {n}, |A| = {len(A)}, systems with all maps distinct and bijective targets: {systems}, not tame: {nontame}')
rot = lambda n: tuple((i + 1) % n for i in range(n))
test('C4 regular', 4, [rot(4)])
test('C5 regular', 5, [rot(5)])
test('C6 regular', 6, [rot(6)])
test('S3 regular', 6, [(1,2,0,5,3,4), (3,4,5,0,1,2)])
test('C6 on 2+3+1', 6, [(1,0,3,4,2,5)])
test('C7 regular', 7, [rot(7)])
test('C8 regular', 8, [rot(8)])
test('C2^3 regular', 8, [(1,0,3,2,5,4,7,6), (2,3,0,1,6,7,4,5), (4,5,6,7,0,1,2,3)])
test('D4 regular', 8, [(1,2,3,0,5,6,7,4), (4,7,6,5,0,3,2,1)])
test('Q8 regular', 8, [(1,2,3,0,5,6,7,4), (4,7,6,5,2,1,0,3)])
test('C4xC2 regular', 8, [(1,2,3,0,5,6,7,4), (4,5,6,7,0,1,2,3)])
test('D4 on 4+4 (two natural actions)', 8, [(1,2,3,0,5,6,7,4), (0,3,2,1,4,7,6,5)])
test('C4xC2 on 4+2+2', 8, [(1,2,3,0,4,5,6,7), (0,1,2,3,5,4,7,6)])
