# S1. Stockmeyer's tournament T_n and its card maps in closed form (named objects only).
#   T_n on {0..2^n-1}: i -> j iff odd(j-i) = 1 (mod 4).
#   Claim (paper, marked.md section 1): the card map at the hole z is
#       f_z(x) = x XOR (2^(k+1) - 1),  k = number of low bits on which x and z agree (k = n iff x = z),
#   an isomorphism T_n - z -> T_n - (z XOR (2^n - 1)); it exchanges odd and even labels;
#   extended by z -> z', its only wrong pair is {z, z XOR 2^(n-1)} (the antipodal arc).
#   Tree form: at the first differing bit v, i -> j iff (i_{v+1} xor j_{v+1}) = i_v  (bits >= n are 0).
import sys
from cstruct import iso, count_isos, card

def odd(z):
    s = 1 if z > 0 else -1
    z = abs(z)
    while z % 2 == 0:
        z //= 2
    return s * z

def T(n):
    p = 2 ** n
    return [[1 if i != j and odd(j - i) % 4 == 1 else 0 for j in range(p)] for i in range(p)]

def k_common(x, z, n):
    k = 0
    while k < n and ((x >> k) & 1) == ((z >> k) & 1):
        k += 1
    return k

def f(z, x, n):
    k = k_common(x, z, n)
    return x ^ ((1 << min(k + 1, n)) - 1)

def tree_arc(i, j, n):
    v = k_common(i, j, n)
    iv = (i >> v) & 1
    nxt = ((i >> (v + 1)) & 1) ^ ((j >> (v + 1)) & 1) if v + 1 < n else 0
    return 1 if nxt == iv else 0

for n in range(1, 7):
    p = 2 ** n
    M = T(n)
    tree_ok = all(M[i][j] == tree_arc(i, j, n) for i in range(p) for j in range(p) if i != j)
    bij = all(sorted(f(z, x, n) for x in range(p)) == list(range(p)) for z in range(p))
    defects = set()
    ok_cards = True
    swap_parity = True
    full_cycle = True
    for z in range(p):
        bad = [(u, v) for u in range(p) for v in range(p) if u != v
               and M[u][v] != M[f(z, u, n)][f(z, v, n)]]
        badpairs = {frozenset(b) for b in bad}
        if any(z not in b for b in badpairs):
            ok_cards = False
        defects.add(tuple(sorted(tuple(sorted(b)) for b in badpairs)) ==
                    ((min(z, z ^ (p >> 1)), max(z, z ^ (p >> 1))),))
        swap_parity &= all((f(z, x, n) ^ x) & 1 for x in range(p))
        # cycle type of the extended map
        x, L = z, 0
        while True:
            x = f(z, x, n); L += 1
            if x == z:
                break
        full_cycle &= (L == p)
    print(f'n={n}: tree form == odd() form: {tree_ok}; f_z bijective: {bij}; '
          f'f_z iso T-z -> T-z\' for all z: {ok_cards}; only defect = antipodal arc: {defects == {True}}; '
          f'swaps parity: {swap_parity}; extended map is one 2^n-cycle: {full_cycle}')
    if n <= 4:
        # card isomorphisms are unique: T_n - z has trivial group and is isomorphic to exactly one other card
        rigid = all(count_isos(card((M, [0] * p), z), card((M, [0] * p), z)) == 1 for z in range(p))
        mates = [sum(1 for w in range(p) if iso(card((M, [0] * p), z), card((M, [0] * p), w))) for z in range(p)]
        print(f'      cards rigid: {rigid}; number of cards isomorphic to T-z (incl. itself): {sorted(set(mates))}')
