"""Round 59 calibration (evidence only, never a result): membership of named graphs in
PR (round-58 marked pair-card rigidity, via the reviewer's independent encoding) and in
PR-plus (two cards with the degree sequence, target or source form, Lean binders literally).

PR-plus, for fixed z: H ranges over the re-wirings of z (H = G with N(z) replaced by A);
tau over bijections with tau z = z and deg_H(tau u) = deg_G(u) for all u.
  target form at (s, z): for all (H, tau):  G - s ~ H - tau(s)        ->  G ~ H
  source form at (r, z): for all (H, tau):  G - tau^{-1}(r) ~ H - r   ->  G ~ H
A triple (s, r, A) is BAD at z if some admissible tau has tau s = r, G - s ~ H - r, H !~ G.
Such a tau exists iff |A| = deg z, deg_H r = deg_G s and the degree multisets of H off {z, r}
and of G off {z, s} agree.  Target form at (s, z) <=> no bad (s, ., .); source form at (r, z)
<=> no bad (., r, .)."""
import itertools, sys
import networkx as nx

R58 = ("/home/db/repositories/recon_conjecture/notes/sketches/conj_kelly_ulam__connected_dominating_or_diam2__"
       "diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__"
       "walk_degenerate__no_h1/r58_side")
sys.dont_write_bytecode = True
sys.path.insert(0, R58)
import redteam_pair_rigid as rt  # c0, no_h1, B (reviewer's encoding of PR)


def iso(A, B):
    return nx.faster_could_be_isomorphic(A, B) and nx.is_isomorphic(A, B)


def rewire(G, z, A):
    H = G.copy()
    H.remove_edges_from([(z, w) for w in list(G[z])])
    H.add_edges_from([(z, w) for w in A])
    return H


def bad_triples(G, z):
    """All (s, r, A) bad at z, as described in the module docstring."""
    V = list(G.nodes())
    dG = dict(G.degree())
    others = [w for w in V if w != z]
    out = []
    for A in itertools.combinations(others, dG[z]):
        H = rewire(G, z, A)
        dH = dict(H.degree())
        if sorted(dH[w] for w in others) != sorted(dG[w] for w in others):
            continue
        if iso(G, H):
            continue
        for s in others:
            Gs = G.subgraph([w for w in V if w != s])
            for r in others:
                if dH[r] != dG[s]:
                    continue
                # degree multisets off {z, r} / {z, s} agree automatically here: equal multisets
                # off z, with one element of the same value removed on each side
                if iso(Gs, H.subgraph([w for w in V if w != r])):
                    out.append((s, r, A))
    return out


def prplus(G):
    V = list(G.nodes())
    tgt, src, nbad = [], [], 0
    for z in V:
        bad = bad_triples(G, z)
        nbad += len(bad)
        bs = {b[0] for b in bad}
        br = {b[1] for b in bad}
        tgt += [(s, z) for s in V if s != z and s not in bs]
        src += [(r, z) for r in V if r != z and r not in br]
    return tgt, src, nbad


def report(name, G):
    G = nx.convert_node_labels_to_integers(G)
    n = G.number_of_nodes()
    Gc = nx.complement(G)
    conn = nx.is_connected(G) and nx.is_connected(Gc)
    d = (nx.diameter(G), nx.diameter(Gc)) if conn else None
    g6 = nx.to_graph6_bytes(G, header=False).decode().strip()
    pr = rt.B(G)
    tgt, src, nbad = prplus(G)
    print(f"{name}: graph6 {g6} n={n} m={G.number_of_edges()} degrees={sorted(dict(G.degree()).values())}")
    print(f"   diam(G), diam(G^c) = {d}  C0={rt.c0(G)}  noH1={rt.no_h1(G)}")
    print(f"   PR (r58, marked, target or source) = {pr}")
    print(f"   PR-plus = {bool(tgt or src)}  target pairs (s,z): {len(tgt)}  source pairs (r,z): {len(src)}"
          f"  bad (z,s,r,A) total: {nbad}  first target: {tgt[:3]}")
    assert (not pr) or tgt or src, "PR must imply PR-plus (compiled pr_sub_prplus)"
    return pr, bool(tgt or src)


def named():
    P = nx.petersen_graph()
    yield "Petersen minus an edge", nx.Graph([e for e in P.edges() if e != (0, 1)])
    Pp = P.copy(); Pp.add_edge(0, 2)
    yield "Petersen plus an edge", Pp
    R = nx.cartesian_product(nx.complete_graph(3), nx.complete_graph(3))
    R = nx.convert_node_labels_to_integers(R)
    e = list(R.edges())[0]
    Rm = R.copy(); Rm.remove_edge(*e)
    yield "K3xK3 (Paley 9) minus an edge", Rm
    T = nx.complement(P)
    e = list(T.edges())[0]
    Tm = T.copy(); Tm.remove_edge(*e)
    yield "T(5) minus an edge", Tm
    W = nx.wheel_graph(6)  # hub + C5
    yield "wheel W5", W
    C = nx.cycle_graph(7); C2 = nx.power(C, 2)  # C7^2, 4-regular circulant
    e = list(C2.edges())[0]
    Cm = C2.copy(); Cm.remove_edge(*e)
    yield "C7^2 minus an edge", Cm
    for g6 in ("I_NtmP]ug", "H^ooXKN"):
        yield "r58 witness " + g6, nx.from_graph6_bytes(g6.encode())


if __name__ == "__main__":
    if len(sys.argv) > 1:
        for g6 in sys.argv[1:]:
            report("arg " + g6, nx.from_graph6_bytes(g6.encode()))
    else:
        for name, G in named():
            report(name, G)
