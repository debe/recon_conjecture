# One more transport of Stockmeyer's tournament, named family only.
# T_n is self-converse: rho(i) = 2^n + 1 - i reverses every arc.  Hence the matrix
# B[i][j] = [i -> rho(j) in T_n] is symmetric: B is a graph Sigma_n with loops, i.e. a graph
# with a distinguished vertex set L (the looped vertices).  i ~ j iff odd(p+1-i-j) = 1 mod 4.
# Unlike a difference graph, Sigma_n has no built-in reflection.  The script checks symmetry,
# |Aut|, and for the natural colour classes (L, residues mod 2 and mod 4) the number of common
# ordered-coloured cards of (Sigma; A, C) and (Sigma; C, A).
from cstruct import *

def odd(z):
    s = 1 if z > 0 else -1
    z = abs(z)
    while z % 2 == 0:
        z //= 2
    return s * z

for n in (2, 3, 4, 5):
    p = 2 ** n
    T = [[1 if i != j and odd(j - i) % 4 == 1 else 0 for j in range(1, p + 1)] for i in range(1, p + 1)]
    assert all(T[i][j] == T[p - 1 - j][p - 1 - i] for i in range(p) for j in range(p) if i != j)
    B = [[T[i][p - 1 - j] for j in range(p)] for i in range(p)]
    assert all(B[i][j] == B[j][i] for i in range(p) for j in range(p))
    L = {i for i in range(p) if B[i][i]}
    M = [[B[i][j] if i != j else 0 for j in range(p)] for i in range(p)]
    S0 = (M, [0] * p)                        # loops forgotten
    S1 = (M, [int(i in L) for i in range(p)])  # loops as a vertex colour
    print(f'Sigma_{n}: order {p}, |L| = {len(L)}, |Aut| without loops {count_isos(S0, S0, 10000)}, '
          f'with loops {count_isos(S1, S1, 10000)}')
    classes = {'L': L, 'notL': set(range(p)) - L}
    for mod in (2, 4):
        for r in range(mod):
            classes[f'{r}mod{mod}'] = {i for i in range(p) if (i + 1) % mod == r}
    names = sorted(classes)
    for base, tag in ((S0, 'plain'), (S1, 'loops kept')):
        out = []
        for x in range(len(names)):
            for y in range(x + 1, len(names)):
                A, C = classes[names[x]], classes[names[y]]
                if len(A) != len(C) or A == C:
                    continue
                X, Y = bicolour(base, A, C), bicolour(base, C, A)
                cc = common_cards(X, Y); ach = iso(X, Y)
                if cc or ach:
                    out.append(f'({names[x]},{names[y]}): {cc}/{p}{" achiral" if ach else ""}')
                if cc == p and not ach:
                    print('   KELLY-ACHIRAL, NOT ACHIRAL:', names[x], names[y], tag)
        print(f'   {tag}: pairs with a common card or achiral: {out if out else "none"}')
