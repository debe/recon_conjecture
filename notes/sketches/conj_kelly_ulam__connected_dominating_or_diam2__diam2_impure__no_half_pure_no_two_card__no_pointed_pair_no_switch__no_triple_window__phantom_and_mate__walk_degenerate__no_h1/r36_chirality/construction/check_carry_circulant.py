# Graph transport of Stockmeyer's carry structure.  Named family only:
#   Gamma(n; m, S): vertices 1..2^n, i ~ j iff odd(|j-i|) mod 2^m lies in S (S = -S).
# For m = 3, S = {1,7} the cyclic shift i -> i+1 (mod 2^n) changes exactly two edges, both at
# the vertex 1 (notebook, Claim 5), so it is a non-extending card map Gamma - 2^n -> Gamma - 1.
# The script reports, for residue-class colourings, |Aut|, the number of common cards of the
# ordered-coloured decks of (Gamma; A, C) and (Gamma; C, A), and achirality.
import sys
from cstruct import *

def odd(z):
    z = abs(z)
    while z % 2 == 0:
        z //= 2
    return z

def Gamma(n, m, S):
    p = 2 ** n
    M = [[0] * p for _ in range(p)]
    for i in range(p):
        for j in range(p):
            if i != j and odd(j - i) % (2 ** m) in S:
                M[i][j] = 1
    return M, [0] * p

def shift_defect(S):
    M, _ = S
    p = len(M)
    return sorted((i + 1, j + 1) for i in range(p) for j in range(i + 1, p)
                  if M[i][j] != M[(i - 1) % p][(j - 1) % p])

fams = [(3, {1, 7}), (4, {1, 15}), (4, {1, 7, 9, 15, 3, 13}), (4, {1, 15, 3, 13}), (4, {1, 15, 5, 11})]
for n in (3, 4, 5):
    p = 2 ** n
    for (m, Sset) in fams:
        if m > n:
            continue
        G = Gamma(n, m, Sset)
        print(f'Gamma(n={n}; mod {2**m}, S={sorted(Sset)}): |Aut| = {count_isos(G, G, 1000)}, '
              f'shift defect pairs = {shift_defect(G)}')
        for mod in (2, 4, 8):
            if mod > p // 2:
                continue
            for a in range(mod):
                for c in range(a + 1, mod):
                    A = {i for i in range(p) if (i + 1) % mod == a}
                    C = {i for i in range(p) if (i + 1) % mod == c}
                    X, Y = bicolour(G, A, C), bicolour(G, C, A)
                    cc = common_cards(X, Y)
                    ach = iso(X, Y)
                    orb = iso(bicolour(G, A, set()), bicolour(G, C, set()))
                    flag = '   <== KELLY-ACHIRAL, NOT ACHIRAL' if (cc == p and not ach) else ''
                    if cc > 0 or flag:
                        print(f'    classes {a},{c} mod {mod}: common {cc}/{p}, achiral {ach}, '
                              f'A in Aut.C {orb}{flag}')
