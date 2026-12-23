"""Control for Part II (Theorem MK, Lemma C5) on Example X only: J = C_5[P_4], C fixed.
No enumeration of graphs, no sampling: one J, one C, the 80 sets of Omega = Gamma.C.
(1) labelled-quotient classes (mod D_5 x bar) of (J; {B, C}) coincide with the symmetrised
    orbitals (Fact 1 at the level of whole graphs);
(2) the quotient decks (labelled P_4's mod reversal x bar) and the sub-quotient counts on
    <= 3 positions separate all classes (what Theorem MK + Lemma C5 predict);
(3) the marked decks in the labelled-quotient model (one damaged label) are pairwise
    different across the 29 off-diagonal classes and the class of {A, C} is recognised;
(4) Aut(G) for G = G(A, C, 0) in the model: stabiliser of the ordered word.
"""
from itertools import permutations, combinations
from collections import Counter

K, P = 5, 4
W = [(i, p) for i in range(K) for p in range(P)]
C = frozenset([(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (3, 1)])
rot = lambda w: ((w[0] + 1) % K, w[1])
refl = lambda w: ((-w[0]) % K, w[1])
def flip(i): return lambda w: (w[0], P - 1 - w[1]) if w[0] == i else w
gens = [rot, refl] + [flip(i) for i in range(K)]
def act(g, X): return frozenset(g(w) for w in X)
Omega = {C}; fr = [C]
while fr:
    nw = []
    for X in fr:
        for g in gens:
            Y = act(g, X)
            if Y not in Omega: Omega.add(Y); nw.append(Y)
    fr = nw
A = act(rot, C)
assert len(Omega) == 80 and A in Omega

def canon(verts, Pm, Rm):
    """canonical form of the ordered-bicoloured induced subgraph of P_4 on verts"""
    verts = sorted(verts); n = len(verts); best = None
    for perm in permutations(range(n)):
        pos = {v: perm[k] for k, v in enumerate(verts)}
        E = tuple(sorted(tuple(sorted((pos[u], pos[v]))) for u, v in combinations(verts, 2)
                         if abs(u - v) == 1))
        key = (n, E, tuple(sorted(pos[v] for v in verts if v in Pm)),
               tuple(sorted(pos[v] for v in verts if v in Rm)))
        if best is None or key < best: best = key
    return best

def label(X, Y, i, drop=None):
    vs = [p for p in range(P) if p != drop]
    return (canon(vs, {p for (j, p) in X if j == i}, {p for (j, p) in Y if j == i}),
            canon(vs, {p for (j, p) in Y if j == i}, {p for (j, p) in X if j == i}))
# label = (type, barred type); bar swaps the two entries
bar = lambda l: (l[1], l[0])
DIH = [[(s * j + r) % K for j in range(K)] for r in range(K) for s in (1, -1)]
def wclass(word):
    c = []
    for d in DIH:
        w = tuple(word[d[j]] for j in range(K))
        c.append(tuple(l[0] for l in w)); c.append(tuple(l[1] for l in w))
    return min(c)
def word(X, Y, dmg=None):
    return [label(X, Y, i, dmg[1] if dmg and dmg[0] == i else None) for i in range(K)]
def subclass(word_, S):
    S = list(S); best = None
    for perm in permutations(range(len(S))):
        T = [S[k] for k in perm]
        adj = tuple(int((T[a] - T[b]) % K in (1, K - 1)) for a, b in combinations(range(len(T)), 2))
        for e in (0, 1):
            key = (adj, tuple(word_[t][e] for t in T))
            if best is None or key < best: best = key
    return best
def counts(word_, m):
    return tuple(sorted(Counter(subclass(word_, S) for S in combinations(range(K), m)).items()))
def deck(X, Y):
    return tuple(sorted(Counter(wclass(word(X, Y, (i, p))) for (i, p) in W).items()))

# symmetrised orbitals by the group action on unordered pairs {X, C}: orbit of {X, C}
# under Gamma, computed through generators on pairs
def orbit_of_pair(X):
    start = frozenset([X, C]); seen = {start}; fr = [start]
    while fr:
        nw = []
        for pr in fr:
            for g in gens:
                q = frozenset(act(g, Z) for Z in pr)
                if q not in seen: seen.add(q); nw.append(q)
        fr = nw
    return frozenset(seen)
orbitals = {}
for X in Omega:
    if X != C: orbitals.setdefault(orbit_of_pair(X), []).append(X)
print('symmetrised orbitals off the diagonal:', len(orbitals))
cls = {o: {wclass(word(X, C)) for X in Xs} for o, Xs in orbitals.items()}
print('(1) each orbital has one labelled-quotient class:', all(len(v) == 1 for v in cls.values()),
      '; classes pairwise distinct:', len({next(iter(v)) for v in cls.values()}) == len(orbitals))
reps = {o: Xs[0] for o, Xs in orbitals.items()}
for m in (1, 2, 3, 4):
    inv = {o: tuple(counts(word(X, C), mm) for mm in range(1, m + 1)) for o, X in reps.items()}
    print('(2) sub-quotient counts on <= %d positions: %d distinct values among %d classes'
          % (m, len(set(inv.values())), len(reps)))
decks = {o: deck(X, C) for o, X in reps.items()}
print('(3) model marked decks pairwise distinct:', len(set(decks.values())) == len(reps),
      '; class of {A,C} found by its deck:',
      sum(1 for o in reps if decks[o] == deck(A, C)) == 1)
wA = word(A, C)
stab = sum(1 for d in DIH if all(wA[d[j]][0] == wA[j][0] for j in range(K)))
exch = sum(1 for d in DIH if all(wA[d[j]][1] == wA[j][0] for j in range(K)))
inner = [sum(1 for f in (lambda p: p, lambda p: P - 1 - p)
             if {f(p) for (j, p) in A if j == i} == {p for (j, p) in A if j == i}
             and {f(p) for (j, p) in C if j == i} == {p for (j, p) in C if j == i}) for i in range(K)]
print('(4) quotient symmetries fixing the ordered word:', stab, ' exchanging A and C:', exch,
      ' inner automorphisms per copy fixing (A, C):', inner)
print('    labels of (A, C) pairwise distinct up to bar:',
      len({min(l) for l in wA}) == K, ' chiral labels:', sum(1 for l in wA if l[0] != l[1]))
