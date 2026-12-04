# Moved holes in the pinned apex form: a test without uniqueness

Paper sketch and finite diagnostics only; no Lean submission. Target: the pinned kernel O1 in [the pinned-pair notebook](../pinned_pair_sep/notebook.md), not the unpinned kernel O2. Throughout, graphs are simple and undirected. Write the two apex vertices as `a,u`, the surviving graph as `X`. In G their attachments are `A,tA`, in K they are `κA,κ⁻¹tA`. The pair edge is unchanged. The two maps from the G apex cards to the K apex cards act on X as κ at hole u and κ⁻¹ at hole a. In the C1.4 gauge the twist exchanges the two apex incidences at a union of split pairs; let J denote the *vertices* of those pairs, L the vertices of all remaining split pairs. Thus X vertices have the same full degrees in G and K. The common full degree of either apex is d.

## What the overlap actually forces

Fix a survivor v. An aligned map f: K−v → G−v would give **both**

- G−{u,κ⁻¹v} ≅ G−{v,b}, with b=f(u);
- G−{a,κv} ≅ G−{v,c}, with c=f(a).

Restrict the two known apex maps at the preimage of v and compose with f restricted at u or a. This is the moved-hole composition in C2.9/KF′, not a new identity. No uniqueness: enumerate every b,c in G−v; b and c must be distinct and have the same adjacency as u and a. Nonempty lists are necessary, not sufficient, for a common f. In particular, arbitrary isomorphisms witnessing separate lists cannot be composed around a cycle as though they agreed on the remaining labels.

## A signed census that eliminates the unknown images

For H put `P(H)=∏_{x∈V(H)} z_{deg_H(x)}` in the polynomial ring over the integers. This records the entire degree multiset as one monomial. For distinct survivors v,w let m(v,w) be the product over **surviving X vertices only**, with their degrees taken in G−{v,w}. These same degrees occur at the same vertices in K−{v,w}: only their edges to the two apexes could differ and their total number of apex neighbours is unchanged. On the split vertices put ε(v)=+1 for v∈A and −1 otherwise.

**Necessary balance (sketch).** For any κ-orbit Θ disjoint from L, aligned cards imply, coefficient by coefficient,

`Σ_{v∈Θ∩J, w∈L} ε(v)ε(w) m(v,w) = 0`.

Indeed, for each v∈Θ sum P over all single deletions of the card at v. Its isomorphism type fixes this sum; no choice of f remains. Sum the difference between G and K over Θ. For second holes u,a, the two differences telescope *separately*, by reindexing v by κ⁻¹ or κ using the known apex maps. For second holes w∈X−v the factor m(v,w) is common. If neither removed vertex is toggled, or both are toggled, the unordered apex degrees are unchanged. They are also unchanged when one toggles but the other has identical incidences to both apexes. The only other case is one removed vertex in J and the other in L. Since Θ misses L, this means v∈J and w∈L. When their signs agree the G apex degrees are d,d−2 and the K degrees are d−1,d−1; when the signs differ the roles reverse. Factor out `z_d z_{d−2} − z_{d−1}²`, nonzero in an integral domain. If either summation set is empty the balance is trivial; otherwise d≥2 because each split pair contributes one neighbour to each apex. This argument uses neither uniqueness of a deletion type nor rigidity of a two-deletion map.

## Separating examples and the limit of summing around an orbit

[verify.py](verify.py) defines two fixtures in full. Run `python3 verify.py` and `python3 verify.py --balanced` here (NetworkX and SymPy). Both have κ rotating two seven-vertex layers in X; t exchanges the layers and inverts κ. Two static pairs carry opposite attachment signs. In both, the apex, the orbit of x₀, and the static pair {s,z} form a matching triangle with one toggle. This is a shortest twist-odd cycle, so Q is not a cut. Both apex cards align by the specified rotations. Exact matrix rank checks H1; exact decorated-quotient isomorphism enumeration checks QA. Neither fixture has the full aligned deck.

| Diagnostic | 21 vertices | 25 vertices (balanced control) |
|---|---:|---:|
| Dimension of orbit-constant functions / observed walk-and-degree rank | 11 / 11 | 15 / 15 |
| Corresponding single cards tying in degree multiset, power traces, and sums of entries of powers | 21 / 21 | 25 / 25 |
| Nonzero signed profile coefficients on each of the two moving orbits | 8 | 0 |
| Moved holes admitting even one candidate in the u row | 0 / 14 | 0 / 14 |
| Moved holes admitting even one candidate in the a row | 0 / 14 | 0 / 14 |

Power comparisons use exact integers through matrix order, sufficient for these sequences by Newton identities and Cayley–Hamilton. They are not isomorphism checks. Candidate rows use exact uncoloured graph isomorphism, allowing every possible image. Already at v=x₀ in the 21-vertex example the u row is empty by two-deletion degree multisets. A cheaper single-card test also distinguishes it: G−x₀ has four edges whose endpoints both have degree 8, K−x₀ has two. This separates the test from the listed walk and degree invariants, not from all previously available diagnostics. G in that fixture has diameter 3.

The 25-vertex control changes only the fixed decoration. Each of s and p now sees the same moving vertices and a marker of the same degree; likewise for z and q. They have opposite attachment signs in each such comparison. The signed contributions cancel even at the odd triangle, although the two-deletion types still differ. The exact row test retains information the orbit balance discards. No claim of residual membership for either control.

**Decision.** The moved-hole test does constrain twists without uniqueness, even beyond the aligned walk comparisons above. The signed census alone cannot force saturation: the balanced noncut control passes it. A route to ML still needs to use the *simultaneous* choices of both apex images and their restrictions at another moved hole, or find a genuine aligned noncut twist. Neither a propagation theorem nor a counterexample to signed-cover reconstruction follows from these tests.

## Orbit tracks: what summing around Θ does and does not propagate

Thinker `OverlapTheory` (paper argument; main-session read, not refereed). Put v_j = κ^j v₀ on a κ-orbit Θ ⊆ J, and in the free abelian group on isomorphism types write U_j = [G−{u,v_j}], A_j = [G−{a,v_j}], D_j = U_{j−1} − A_j.

**Ejection bound.** If the card map chosen at v_j sends e_j ∈ {0,1,2} of the two apexes outside the apex pair, then ‖D_{j+1} − D_j‖₁ ≤ 2e_j. Reason: U_{j−1} + A_{j+1} is the two-deletion multiset at the two apex *images*, U_j + A_j the one at the two original apexes, and each displaced apex changes at most two coefficients. So the total variation of D around Θ is a lower bound on forced ejections. If every hole admits a pair-preserving chart, D_j is constant. Then either U_{j−1} = A_j throughout, or both tracks are constant on their own. When τΘ = Θ the nonzero constant case is impossible, because τ identifies the two track multisets.

**No map propagation for free.** Suppose charts at two distinct frame holes v, w agree as ambient maps on K−{v,w}. Then their common image is G−{v,w}, each fixes the other hole, and they glue. The only unseen edge is vw, and it is unchanged inside X. So agreement is **equivalent** to a global isomorphism fixing both holes, and it may not be taken from an abstract two-card coincidence. C2.9/KF′ and R3 use collision restrictions to identify names. The orbit balance instead eliminates the names: it is a necessary test and cannot force saturation once the signed counts balance.

**Reported, not reproduced here.** The thinker also described a 16-vertex PAO fixture. In it G and its complement both have diameter 2, H1 holds (degree columns 5, 6, 7, then w₂…w₇, determinant −908), (QA) holds on X, the apex maps are pinned, A_X b_L = 0, the pointwise closed walks tie through power 16, and the signed histogram is nonzero (eight distinct background multisets). It addresses the diameter-3 caveat above. UNVERIFIED in this repo: `verify.py` does not encode it. Its own limit applies: the two-card degree filters at the individual apexes already reject it, and it is not aligned.

## Status of the line

- Done: the moved-hole comparison constrains twists **without** any uniqueness premise (orbit balance, ejection bound).
- Not done: neither yields ML. Balanced signed counts (the 25-vertex control) leave saturation open. Map agreement across holes is equivalent to the conclusion, so it cannot be assumed.
- Next, if the line continues: use the *simultaneous* choice of both apex images, b = f(u) and c = f(a), at one hole together with their restrictions at a second moved hole (C2.9 composition at κ-moved holes, triage R3). The quantity to bound is the ejection count Σ e_j through the variation of D.
