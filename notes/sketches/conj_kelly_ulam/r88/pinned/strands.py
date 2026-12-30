"""Two-strand designs: strand 1 = (a=x0, x1=b, ..., x_{L-1}=c) an f-cycle; strand 2 = tau(strand 1) without u.
variant 'S': f(tau x_k) = tau x_{k+1} (k=1..L-2), f(tau x_{L-1}) = tau x_1   (cycle of length L-1; theta_W = 1)
variant 'R': f(tau x_k) = tau x_{k-1} (k=2..L-1), f(tau x_1) = tau x_{L-1}   (reversed)
extra: e pairs of tau-paired f-cycles of length ell (f tau = tau f on them, or inverted), and z points fixed by tau and f."""
import sys, random
from gensys import search
def design(L, var, extras, z):
    X = list(range(L)); Y = [None] + list(range(L, 2*L-1)); u = 2*L-1; n = 2*L
    tau = [0]*n; f = [0]*n
    tau[0] = u; tau[u] = 0
    for k in range(1, L): tau[X[k]] = Y[k]; tau[Y[k]] = X[k]
    for k in range(L): f[X[k]] = X[(k+1) % L]
    f[u] = u
    if var == 'S':
        for k in range(1, L): f[Y[k]] = Y[k+1] if k < L-1 else Y[1]
    else:
        for k in range(1, L): f[Y[k]] = Y[k-1] if k > 1 else Y[L-1]
    for (ell, inv) in extras:
        P = list(range(n, n+ell)); Qv = list(range(n+ell, n+2*ell)); n += 2*ell
        tau += [0]*(2*ell); f += [0]*(2*ell)
        for k in range(ell):
            tau[P[k]] = Qv[k]; tau[Qv[k]] = P[k]; f[P[k]] = P[(k+1) % ell]
            f[Qv[k]] = Qv[(k-1) % ell] if inv else Qv[(k+1) % ell]
    for _ in range(z): tau.append(n); f.append(n); n += 1
    return n, tau, f, u
if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); tries = int(sys.argv[2])
    for L in range(3, 9):
        for var in 'SR':
            for extras in ([], [(L, 0)], [(L, 1)], [(L-1, 0)], [(L-1, 1)], [(2, 0)], [(3, 0)], [(3, 1)], [(L, 1), (L-1, 1)]):
                for z in (0, 1):
                    n, tau, f, u = design(L, var, extras, z)
                    if n > 26: continue
                    nc, stat, res = search(n, tau, f, u, tries, rng)
                    print('L', L, var, extras, 'z', z, 'n', n, 'classes', nc, sorted(stat.items(), key=str), flush=True)
                    for r in res: print('EXOTIC?', r, flush=True)
