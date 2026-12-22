# Applicability and the natural generalisation (sketch, nothing here is checked)

## The fixed control

See `../r34_parent/README.md`: rank 6 of 14, and an already covered class. No witness.

## A limit on every "Delta = 0" certificate

The features c3, c4, walks and degrees are all constant on vertices with isomorphic
cards. So `Separates G` forces the cards of G to be pairwise non-isomorphic, and the
certificate can only reach the card-distinct part of the residual. Compare
`walk_degenerate/t1.md` section 3.2: transposing two non-twin vertices with isomorphic
cards gives an aligned K != G. The same limit applies to the generalisation below.

## Kelly-range edge census (sketch)

For a graph F on a vertices let g_F(v) be the number of a-sets S containing v with
G[S] isomorphic to F. Let G, K be aligned (G - v isomorphic to K - v for all v).

1. g_F is tied when a < n: g_F(v) is the total count in G minus the count in G - v,
   and the total is recognizable by Kelly.
2. If a + b < n, then g_F^T Delta g_F' = 0. The sum over u, v of g_F(u) A(u,v) g_F'(v)
   is a sum over pairs (S, T) of the number of ordered adjacent (u, v) in S x T. Group
   by W = S union T: the contribution depends only on the isomorphism type of G[W],
   and |W| <= a + b < n, so the grouped sum is recognizable by Kelly.
3. With U the walk/degree space, let V = U + span{g_F : |F| <= l}, where 2l < n.
   If V is everything, the argument of `aligned_eq_of_separates` applies unchanged:
   first Delta g_F = 0 for each F, then every row of Delta is 0, so K = G.

The pair (c3, c4) of r34 is the smallest interesting instance. Step 2 needs only the
induced-subset form of Kelly's lemma, not the linked-homomorphism decomposition of r34.

This enlarges the class from "c3 and c4 supply the missing directions" to "patterns on
fewer than n/2 vertices supply them". What remains among card-distinct graphs is then a
nonzero integer vector orthogonal to U and to all pattern counts below n/2.

It says nothing about graphs with two isomorphic cards at non-twin vertices.
Not known: whether the residual contains any graph satisfying either condition.
