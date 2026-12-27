import sympy as sp, itertools
N = 12; C = [2, 5, 6, 7, 10]
adj = lambda i, j: ((j - i) % N in C) or {i, j} == {0, 1}
A = sp.Matrix(N, N, lambda i, j: 1 if adj(i, j) else 0)
tau = [(1 - t) % N for t in range(N)]
W = [sp.ones(N, 1)]
for k in range(5): W.append(A * W[-1])
M = sp.Matrix.hstack(*W)
print('T =', [[int(W[k][x]) for x in range(N)] for k in range(6)])
print('rank', M.rank())
cs, As = [], []
for x in range(N):
    b = sp.zeros(N, 1); b[x] += 1; b[tau[x]] += 1
    sol = sp.linsolve((M, b))
    (q,) = sol
    den = sp.ilcm(*[sp.Rational(t).q for t in q])
    a = [int(t * den) for t in q]
    g = sp.igcd(den, *a)
    cs.append(int(den // g)); As.append([t // g for t in a])
    assert all(cs[-1] * b[y] == sum(As[-1][k] * W[k][y] for k in range(6)) for y in range(N))
print('cX =', cs)
print('aX =', As)
reps = [i for i in range(N) if i < tau[i]]
mg = [(i, j) for i in reps for j in reps if i != j and (adj(i, j) != adj(i, tau[j]) or adj(j, i) != adj(j, tau[i]))]
rel = lambda i, j: i < tau[i] and j < tau[j] and (adj(i, j) != adj(i, tau[j]))
print('reps', reps)
print('rel pairs', [(i, j) for i in reps for j in reps if i != j and rel(i, j)])
for a, b, c in itertools.combinations(reps, 3):
    e = lambda i, j: rel(i, j) or rel(j, i)
    if e(a, b) and e(b, c) and e(a, c):
        print('triangle', a, b, c); break
