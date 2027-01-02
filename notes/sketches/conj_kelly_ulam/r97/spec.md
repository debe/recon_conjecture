# Round 97: specification for a new tool

Setting. G, K graphs on V = {1..n}, n >= 3, aligned hypomorphs: for every v an isomorphism f_v : G - v -> K - v. Extend f_v to a
permutation p_v of V with p_v(v) = v. Wanted: one isomorphism G -> K, or a contradiction from K not isomorphic to G.
Object of study: the SYSTEM (p_v)_v, not one card. Exact facts: p_v carries A_G to A_K except in row and column v;
q_uv = p_u^-1 p_v carries G - v - p_v^-1(u) onto G - u - p_u^-1(v) (an isomorphism between two-vertex-deleted subgraphs).

A tool is a definition plus one theorem about it, usable for all n. It must pass ALL of these tests:
 T1 (system)       It uses all n maps at once. One card plus global quotient data is refuted (r96/twowalk.md section 5).
 T2 (direction)    The theorem fails for tournaments, or a step visibly uses A = A^T. Say which step. Stockmeyer's pairs are the control.
 T3 (arity)        It does not transfer verbatim to 3-uniform hypergraphs. Control on 5 points: triples complementary to the edges of
                   P5, and of K3 + K2, are hypomorphic and not isomorphic.
 T4 (finite)       It uses finiteness (infinite forests are counterexamples).
 T5 (order 2)      It uses n >= 3 (K2 and 2K1).
 T6 (not a renaming) Let K = G and p_v = s_v with s_v automorphisms or card automorphisms. If the conclusion is then equivalent to the
                   conjecture, or the hypothesis is equivalent to K isomorphic to G, it is a restatement. Discard it.
 T7 (not blind)    It gives information for G24 (r81-82), strongly regular graphs minus a vertex, C19^5 minus a vertex, and for the graph in
                   r94/r92 notes where walk data are blind. Trivial information there means discard.
 T8 (new)          Grep notes/ first: notes/rounds/*.md, notes/open_core.md, fields_menu.md, undeepened_lines.md, deep/ notebooks.
                   Dead: uniform averaging of the maps, generated groups of near-automorphisms, walk and tree identities, linear
                   elimination over cards, marginals, Ulam stability, gluing beyond one unit, one-card refinements.

Honest failure is a good result. Small cases may refute, never support.
