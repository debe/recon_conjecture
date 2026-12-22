# Near-seed for CS built from Ivanov's four-port selector (arXiv:2608.11930, Section 2).
# One named family, no enumeration.
#   Selector: ports p1..p4, pair vertices q_ij (6), a clique of 6 vertices z_F, one for each
#   labelled path F in the Even(4)-orbit of the path 1-2-3-4; p_i ~ q_jk iff i in {j,k};
#   z_F ~ q_ij iff ij is an edge of F.
#   K(a) = selector with port p_i replaced by an independent class P_i of a_i false twins.
#   Colours: A = P_1, C = P_2.
# Notebook Claim 7 predicts for a = (s, s, s, s+1): A in Aut(K).C, no exchanging automorphism,
# and the s+1 cards at P_4 are common to the ordered-coloured decks of (K;A,C) and (K;C,A).
# For a = (1,1,1,2,3): not available with four ports; the five-class variant needs r = 6.
import itertools
from cstruct import *

def sign(p):
    s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                s = -s
    return s

def selector(a):
    r = 4
    base = [(0, 1), (1, 2), (2, 3)]
    fam = set()
    for p in itertools.permutations(range(r)):
        if sign(p) == 1:
            fam.add(frozenset(frozenset((p[i], p[j])) for (i, j) in base))
    fam = sorted(fam, key=lambda F: sorted(map(sorted, F)))
    pairs = [frozenset(c) for c in itertools.combinations(range(r), 2)]
    names = []
    classes = []
    for i in range(r):
        cl = []
        for t in range(a[i]):
            cl.append(len(names)); names.append(('P', i, t))
        classes.append(cl)
    qi = {}
    for pr in pairs:
        qi[pr] = len(names); names.append(('q', tuple(sorted(pr))))
    zi = []
    for F in fam:
        zi.append(len(names)); names.append(('z',))
    E = []
    for i in range(r):
        for v in classes[i]:
            E += [(v, qi[pr]) for pr in pairs if i in pr]
    E += [(zi[s], zi[t]) for s in range(len(zi)) for t in range(s)]
    for s, F in enumerate(fam):
        E += [(zi[s], qi[pr]) for pr in F]
    return from_edges(len(names), E), classes, len(fam)

S, cl, nf = selector((1, 1, 1, 1))
print('selector: order', len(S[1]), ', paths in the family', nf, ', |Aut| =', count_isos(S, S, 100000))
for a in [(2, 2, 2, 3), (3, 3, 3, 4), (1, 1, 1, 2)]:
    K, cl, _ = selector(a)
    A, C = set(cl[0]), set(cl[1])
    X, Y = bicolour(K, A, C), bicolour(K, C, A)
    k = len(K[1])
    # which cards are common: test card z of X against the cards of Y
    dY = [card(Y, z) for z in range(k)]
    used = [False] * k
    hit = []
    for z in range(k):
        cz = card(X, z)
        for w in range(k):
            if not used[w] and iso(cz, dY[w]):
                used[w] = True; hit.append(z); break
    where = {}
    for z in hit:
        lab = next((f'P{i+1}' for i in range(4) if z in cl[i]), 'core')
        where[lab] = where.get(lab, 0) + 1
    print(f'a={a}: k={k}, A in Aut.C: {iso(bicolour(K, A, set()), bicolour(K, C, set()))}, '
          f'exchanging automorphism: {iso(X, Y)}, common coloured cards {len(hit)}/{k} at {where}')

# Claim 1(a) and the bookkeeping of Claim 2(i), tested in the graph world on a non-achiral
# structure: for K = selector(2,2,2,3), A = P1, C = P2, the padded graphs G(2,1) and G(1,2)
# must share at least 3 (cards at P4, lifted coloured card maps) + 2 (cards at the two twins of
# the larger class, both G(1,1)) + 1 (card at the single twin: G(2,0) against G(0,2), orbit
# hypothesis) = 6 cards, and must not be isomorphic.
for a in [(2, 2, 2, 3), (3, 3, 3, 4)]:
    K, cl, _ = selector(a)
    A, C = set(cl[0]), set(cl[1])
    for (m, l) in [(2, 1), (3, 2)]:
        G = add_twins(K, [(m, A, 0), (l, C, 0)])
        H = add_twins(K, [(m, C, 0), (l, A, 0)])
        n = len(G[1])
        print(f'a={a}, padded level ({m},{l}), order {n}: isomorphic {iso(G, H)}, '
              f'common cards {common_cards(G, H)}/{n} (predicted at least {a[3] + (3 if (m, l) == (2, 1) else m)})')
