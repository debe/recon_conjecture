# S3. Design D1: Stockmeyer's coloured tournament (T_n; odd, even) carried by a graph through ports.
#   Gamma(T): vertices out_z, in_z; out_z ~ in_z; out_i ~ in_j iff i -> j in T.
#   Colour c = (port type, parity of z), c' = (port type, opposite parity).
#   (Gamma; c) and (Gamma; c') are not isomorphic (T_n has no parity-exchanging automorphism).
# Which coloured cards match, and what the failing set is.
import sys
from cstruct import iso, card
from s1_stockmeyer_closed_form import T  # prints the S1 table again; harmless

def ports(n):
    p = 2 ** n
    M = T(n)
    N = [[0] * (2 * p) for _ in range(2 * p)]
    for i in range(p):
        N[i][p + i] = N[p + i][i] = 1            # out_i = i, in_i = p + i
        for j in range(p):
            if i != j and M[i][j]:
                N[i][p + j] = N[p + j][i] = 1
    c = [('out', z % 2) for z in range(p)] + [('in', z % 2) for z in range(p)]
    cp = [('out', 1 - z % 2) for z in range(p)] + [('in', 1 - z % 2) for z in range(p)]
    return N, c, cp, p

for n in (2, 3, 4):
    N, c, cp, p = ports(n)
    print(f'n={n}: order {2 * p}; (Gamma;c) iso (Gamma;c\'):', iso((N, c), (N, cp)))
    half = p >> 1
    match = {}
    for z in range(2 * p):
        a = card((N, c), z)
        match[z] = [w for w in range(2 * p) if iso(a, card((N, cp), w))]
    good = [z for z in match if match[z]]
    # is there a perfect matching of cards?  (each card here matches at most one card)
    print('   cards with a partner:', len(good), 'of', 2 * p,
          '; partners all distinct:', len({tuple(match[z]) for z in good}) == len(good))
    print('   failing set: all', 2 * p - len(good), 'cards' if not good else 'cards (see list)')
