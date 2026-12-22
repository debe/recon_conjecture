# Tournament side of the sanity test.  Named objects only:
#   T_n = Stockmeyer's tournament on {1..2^n}: i -> j iff odd(j-i) = 1 (mod 4).
#   Colours O = odd labels, E = even labels.
# (1) (T_n; O, E) and (T_n; E, O): common cards of the ordered-coloured decks, and whether a
#     colour-exchanging automorphism exists.
# (2) T_n = D(T_{n-1}) (the doubling of the notebook) is checked literally.
# (3) Twin padding (Theorem 1 of the notebook) run in the digraph world, where seeds exist:
#     G(a,c) = T + a twins with out-neighbourhood O + c twins with out-neighbourhood E, against
#     G(c,a).  Prints, level by level, isomorphic / hypomorphic.
from cstruct import *

def odd(z):
    z = abs(z) if z > 0 else z
    s = 1 if z > 0 else -1
    z = abs(z)
    while z % 2 == 0:
        z //= 2
    return s * z

def T(n):
    p = 2 ** n
    M = [[0] * p for _ in range(p)]
    for i in range(1, p + 1):
        for j in range(1, p + 1):
            if i != j and odd(j - i) % 4 == 1:
                M[i - 1][j - 1] = 1
    return M, [0] * p

def doubling(S, A):
    # D(T;O,E): copy 1 = odd new labels, copy 2 = even new labels; u_1 -> v_2 iff same colour.
    M, _ = S
    p = len(M)
    N = [[0] * (2 * p) for _ in range(2 * p)]
    for a in range(p):
        for b in range(p):
            if a != b:
                N[2 * a][2 * b] = M[a][b]          # copy 1: labels 2a+1 (index 2a)
                N[2 * a + 1][2 * b + 1] = M[a][b]  # copy 2: labels 2a+2 (index 2a+1)
            same = ((a in A) == (b in A))
            if same:
                N[2 * a][2 * b + 1] = 1
            else:
                N[2 * b + 1][2 * a] = 1
    return N, [0] * (2 * p)

for n in (1, 2, 3, 4):
    S = T(n)
    p = 2 ** n
    O = {i for i in range(p) if (i + 1) % 2 == 1}
    E = set(range(p)) - O
    X, Y = bicolour(S, O, E), bicolour(S, E, O)
    print(f'T_{n}: |Aut| =', count_isos(S, S), '; common coloured cards (T;O,E) vs (T;E,O):',
          common_cards(X, Y), 'of', p, '; exchanging automorphism:', iso(X, Y),
          '; O in Aut.E:', iso(bicolour(S, O, set()), bicolour(S, E, set())))
    if n >= 2:
        P = T(n - 1)
        q = 2 ** (n - 1)
        Oq = {i for i in range(q) if (i + 1) % 2 == 1}
        print('   T_n == D(T_{n-1}; O, E) literally:', doubling(P, Oq)[0] == S[0])

print()
print('twin padding in the digraph world, seed (T_n; O, E):')
for n in (1, 2, 3):
    S = T(n)
    p = 2 ** n
    O = {i for i in range(p) if (i + 1) % 2 == 1}
    E = set(range(p)) - O
    for (a, c) in [(1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2)]:
        G = add_twins(S, [(a, O, 'A'), (c, E, 'C')])
        H = add_twins(S, [(a, E, 'A'), (c, O, 'C')])
        m = len(G[1])
        print(f'   n={n} level ({a},{c}) order {m}: isomorphic {iso(G, H)}, common cards '
              f'{common_cards(G, H)} of {m}')
