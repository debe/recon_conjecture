# S2b. Kocay's 3-graphs Gamma^n for general n (Cooper-Okur arXiv:2312.16152v2, Defs 6-13, read in
# this round from the PDF):  labels 1..2^n (mod V_n);
#   G^3_3 = {i-1,i,i+1} + {i-3,i,i+3}, i = 1..8;  G^n_n = all lifts mod 8 of the triples of G^3_3;
#   G^3_2 = {i,i+2,i+4}, i = 1..4;  G^n_k = p0(G^{n-1}_k) + p1(G^{n-1}_k), p0(i) = 2i, p1(i) = 2i-1;
#   Gamma^n = sum_{k=2..n} G^n_k;  links L0 = classes mod 4 (1,2),(3,0), L1 = (1,0),(2,3).
# Claim tested: with x = label - 1, the card maps are Stockmeyer's prefix flips
#   f_z(x) = x XOR (2^(k+1)-1), k = common low-bit prefix of x and z:  f_z(Gamma - z) = Gamma - z',
#   f_z(L0 - z) = L1 - z', z' = z XOR (2^n - 1); the extended map is wrong only on triples that
#   contain both z and its antipode z XOR 2^(n-1).
import itertools, sys
def mV(i, n):
    return (i - 1) % (2 ** n) + 1
def G33():
    E = set()
    for i in range(1, 9):
        E.add(frozenset((mV(i - 1, 3), i, mV(i + 1, 3)))); E.add(frozenset((mV(i - 3, 3), i, mV(i + 3, 3))))
    return E
def Gnn(n):
    E = set()
    cls = lambda r: [j for j in range(1, 2 ** n + 1) if (j - r) % 8 == 0]
    for e in G33():
        a, b, c = sorted(e)
        for x in cls(a):
            for y in cls(b):
                for z in cls(c):
                    E.add(frozenset((x, y, z)))
    return E
def Gnk(n, k):
    if k == n:
        return Gnn(n)
    if n == 3:
        return {frozenset((i, mV(i + 2, 3), mV(i + 4, 3))) for i in range(1, 5)}
    prev = Gnk(n - 1, k)
    return {frozenset(mV(2 * v, n) for v in e) for e in prev} | {frozenset(mV(2 * v - 1, n) for v in e) for e in prev}
def Gamma(n):
    E = set()
    for k in range(2, n + 1):
        Ek = Gnk(n, k)
        assert not (E & Ek)
        E |= Ek
    return E
def link(n, pairs):
    cls = lambda r: [j for j in range(1, 2 ** n + 1) if j % 4 == r]
    return {frozenset((a, b)) for (r, s) in pairs for a in cls(r) for b in cls(s)}
def f(z, x, n):
    k = 0
    while k < n and ((x >> k) & 1) == ((z >> k) & 1):
        k += 1
    return x ^ ((1 << min(k + 1, n)) - 1)
for n in (3, 4, 5):
    p = 2 ** n
    G = Gamma(n); L0 = link(n, [(1, 2), (3, 0)]); L1 = link(n, [(1, 0), (2, 3)])
    ok = True; defects = set(); linkdef = 0; shapes = set()
    for z in range(p):
        g = {x + 1: f(z, x, n) + 1 for x in range(p)}
        hole, img, anti = z + 1, g[z + 1], (z ^ (p >> 1)) + 1
        imgG = {frozenset(g[v] for v in e) for e in G if hole not in e}
        imgL = {frozenset(g[v] for v in e) for e in L0 if hole not in e}
        ok &= imgG == {e for e in G if img not in e} and imgL == {e for e in L1 if img not in e}
        bad = [e for e in G if hole in e and frozenset(g[v] for v in e) not in G]
        linkdef += sum(1 for e in L0 if hole in e and frozenset(g[v] for v in e) not in L1)
        defects.add(len(bad))
        shapes.add(all(anti in e for e in bad))
    print(f'n={n}: |Gamma|={len(G)}; prefix flips are card maps Gamma-z -> Gamma-z\' taking L0 to L1: {ok}; '
          f'number of wrong triples per hole: {sorted(defects)}; all wrong triples contain the antipode: {shapes == {True}}; '
          f'wrong link pairs at the hole (total): {linkdef}')
