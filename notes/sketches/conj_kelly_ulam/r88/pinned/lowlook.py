import sys, ast, sympy
lines = [l for l in open(sys.argv[1]) if l.startswith('LOW')]
for L in lines[:int(sys.argv[2])]:
    d, n, E, tau, f = ast.literal_eval(L[4:])
    M = [[0]*n for _ in range(n)]
    for x, y in E: M[x][y] = M[y][x] = 1
    A = sympy.Matrix(M); one = sympy.ones(n, 1); rows = []; w = one
    for k in range(n): rows.append(list(w)); w = A*w
    deg = [sum(r) for r in M]
    for j in set(deg): rows.append([int(deg[x] == j) for x in range(n)])
    R = sympy.Matrix(rows)
    # tau-invariant kernel: vectors lam with R lam = 0 and lam tau-invariant
    S = sympy.zeros(n, n)
    for x in range(n): S[x, x] += 1; S[x, tau[x]] -= 1
    ker = sympy.Matrix.vstack(R, S).nullspace()
    print('n', n, 'deg', deg); print('tau', tau); print('f  ', f)
    a, u, b, bp = n-4, n-3, n-2, n-1
    for v in ker:
        v = v * sympy.ilcm(*[x.q for x in v]); print('invisible tau-invariant vector', list(v))
        Av = A*v
        print('  A v =', list(Av), ' eigen?', [ (Av[i]/v[i]) if v[i]!=0 else None for i in range(n)])
        print('  v o f - v', [v[f[x]]-v[x] for x in range(n)])
    print('  N(a)', [x for x in range(n) if M[a][x]], 'N(u)', [x for x in range(n) if M[u][x]], 'N(b)', [x for x in range(n) if M[b][x]], "N(b')", [x for x in range(n) if M[bp][x]])
