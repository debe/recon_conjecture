from itertools import permutations, combinations
def crn_vertices(n, E, X):
    E = {frozenset(e) for e in E}; adj = lambda a, b: frozenset((a, b)) in E
    rigid = []
    for z in range(n):
        Vz = [u for u in range(n) if u != z]; ok = True
        for v in range(n):
            Vv = [u for u in range(n) if u != v]
            for perm in permutations(Vv):
                f = dict(zip(Vz, perm))
                if all(adj(a, b) == adj(f[a], f[b]) for a, b in combinations(Vz, 2)) and all((a in X) == (f[a] in X) for a in Vz) and ((z in X) == (v in X)):
                    if {f[u] for u in Vz if adj(u, z)} != {u for u in Vv if adj(u, v)}: ok = False
        if ok: rigid.append(z)
    return rigid
P4 = [(0,1),(1,2),(2,3)]
for r in range(5):
    for X in combinations(range(4), r):
        print('P4', X, 'rigid at', crn_vertices(4, P4, set(X)))
P5 = [(0,1),(1,2),(2,3),(3,4)]
house = [e for e in combinations(range(5), 2) if e not in P5]
print('P5 rigid at', crn_vertices(5, P5, set()), ' house rigid at', crn_vertices(5, house, set()))
