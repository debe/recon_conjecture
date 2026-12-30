"""Round 84 TWIN: what MARKING's frame substitution (r84_marking/Frame.lean, `sub`) does to the tree
filtration, to |F| and to the C4.9 bound.  [script]; exact rationals; explicit graphs only.

sub G: 8 new tau-fixed vertices carrying the frame FE, every old vertex joined to frame vertices 0..3.
Also: the card of sub G at frame vertex 5 identifies the old vertices by degree (frame_card_reflect).
"""
from twin_lib import (graph, diameter, complement, colour_refinement, quotient, tree_filtration,
                      delete, to_graph6)
from witness import report, g16

FE = [(0, 1), (0, 3), (0, 4), (0, 6), (0, 7), (1, 4), (2, 3), (2, 5), (2, 6), (2, 7), (3, 7),
      (4, 5), (4, 7), (6, 7)]


def sub(A, tau):
    n = len(A)
    B = [row + [0] * 8 for row in A] + [[0] * (n + 8) for _ in range(8)]
    for c, d in FE:
        B[n + c][n + d] = B[n + d][n + c] = 1
    for a in range(n):
        for c in range(4):
            B[a][n + c] = B[n + c][a] = 1
    return B, list(tau) + list(range(n, n + 8))


def from_graph6(s):
    data = [ord(ch) - 63 for ch in s]
    n, bits = data[0], []
    for x in data[1:]:
        bits += [(x >> k) & 1 for k in range(5, -1, -1)]
    A = [[0] * n for _ in range(n)]
    it = iter(bits)
    for j in range(1, n):
        for i in range(j):
            A[i][j] = A[j][i] = next(it)
    return A


def tau_from_refinement(A):
    """Under H1 the stable colour classes are the tau-orbits; read tau off classes of size <= 2."""
    col = colour_refinement(A)
    cls = {}
    for v, c in enumerate(col):
        cls.setdefault(c, []).append(v)
    assert all(len(c) <= 2 for c in cls.values()), "a stable class has more than two vertices"
    tau = list(range(len(A)))
    for c in cls.values():
        if len(c) == 2:
            tau[c[0]], tau[c[1]] = c[1], c[0]
    return tau


def frame_card_degrees(A, n0):
    """Degrees in sub G - (frame vertex 5): old vertices versus the seven remaining frame vertices."""
    C = delete(A, n0 + 5)
    deg = [sum(r) for r in C]
    return sorted(set(deg[:n0])), sorted(deg[n0:])


def both(name, A, tau, twins=()):
    n = len(A)
    degs = [sum(r) for r in A]
    print(f"-- degree window [2, n-3] for {name}: min {min(degs)}, max {max(degs)}, n-3 = {n - 3}:"
          f" {'inside' if 2 <= min(degs) and max(degs) <= n - 3 else 'OUTSIDE'}")
    _, _, b0 = report(name, A, tau, twins=twins)
    B, tb = sub(A, tau)
    _, _, b1 = report(f"sub({name})", B, tb, twins=twins)
    d0, d1 = [len(b) for b in b0], [len(b) for b in b1]
    L = max(len(d0), len(d1))
    d0 += [d0[-1]] * (L - len(d0)); d1 += [d1[-1]] * (L - len(d1))
    print(f"   dim P_k(sub) - dim P_k: {[y - x for x, y in zip(d0, d1)]}   (compiled bound: at most 8)")
    old, fr = frame_card_degrees(B, n)
    print(f"   card at frame vertex 5: old-vertex degrees in [{old[0]}, {old[-1]}], frame-vertex degrees {fr}"
          f"  -> disjoint: {not set(range(old[0], old[-1] + 1)) & set(fr)}")


def main():
    A, tau, v = g16()
    tw = [("A=(R0,R0')", v["R0", 1], v["R0p", 1]), ("C=(R1,R1')", v["R1", 1], v["R1p", 1])]
    both("G16", A, tau, tw)
    # MARKING's T22 (graph6 from r84/marking.md); tau recovered from colour refinement
    T = from_graph6("U?}z~JayEdzItWN~d~w~~_?I??S?AA??l?@IO?J?")
    both("T22", T, tau_from_refinement(T))
    # a thin-filtration core inside the degree window
    import prime_variant
    A, tau = prime_variant.w2(14)
    c = (14 - 1) // 2
    both("W2(14)", A, tau, [("x_c|x_c-1", c, c - 1), ("x_c-1|x_c-2", c - 1, c - 2)])


if __name__ == "__main__":
    main()
