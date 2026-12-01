# Independent review of the signed-cover foundations (paper only)

## Extension: distinguish E′ from E and E-set

**The original general E′ in [t4 §2](t4.md#2-lemma-e-re-verified-plan-step-1) lacked the equal-degree hypothesis now stated there.** Its other local assumptions transport neighbours of the missing vertex into neighbours, but do not imply that every target neighbour is reached.

Take `V = {0,1,2}`, holes `x = x′ = 0`, `K` edgeless, `G` with just edge `01`. Let `α = (0 1 2)` on `K`, `β = (0 1)` on `G`, and `f` the identity on the common edgeless card `{1,2}`. Both permutations are automorphisms. Then:

- `f(α0) = 1 = β0`, and `α0 ≠ 0`.
- The intertwining condition on neighbours is vacuous: `N_K(0)` is empty.
- `α⁻¹0 = 2`; `02` is absent in both graphs, as the exceptional-pair condition requires.
- Extending `f` by `0 ↦ 0` sends the nonedge `01` to an edge.

**Repair:** require `deg_K(x) = deg_G(x′)`. For each neighbour other than `α⁻¹x`, the intertwining identity and card isomorphism send it to a neighbour of `x′`; the exceptional-pair condition handles `α⁻¹x`. Injectivity and equal degrees now give equality of the two neighbourhoods. Equal *total edge counts* also suffice since the cards are isomorphic. Thus the repair is automatic for signed-cover twists, which replace a matching by a matching. The example attacks only the standalone statement, not hypomorphism or ML.

**E and E-set do not need this repair.** In their common-involution, pinned-partner setting, put `A = N_K(τx) ∖ {x}`. The card map takes `A` *onto* `N_G(τx) ∖ {x}`. The E-set hypothesis `f(τA) = τf(A)` therefore gives the entire missing neighbourhood apart from `τx`; the internal pair has the same edge state by assumption. E's pointwise hypothesis implies that set equality. [pinned_pair_sep C1.1(1)](deep/pinned_pair_sep/notebook.md#c11-theorem-sp-sep--e-set-as-one-statement) uses this pinned argument, not general E′.

The three-vertex witness was evaluated directly against the listed premises. This is a paper sketch, not a gate verdict.

## FPK, PM and QD(b): independent Opus pass

A fresh read-only `claude-opus-5-5` referee re-derived the following arguments on paper. The E′ witness above is from the main session, not that referee or Allgoerithm.

- **FPK** ([t5 §4.1](t5.md#41-fixed-point-kelly-lemma)): no gap found. The induced Kelly statement counts **vertex subsets**, not embeddings. In each graph the common involution acts on subsets inducing `X`, pairing every non-invariant subset with a distinct partner. Equal totals therefore give equal *parities* of invariant-subset counts for `|X| < n`. This alone does not identify a particular pair deletion.
- **PM** ([t2 §5.2](t2.md#52-theorem-pm), round 15): no gap found, taking the row identity `(R)` as input. Under H1 every row of the adjacency difference is antisymmetric. Symmetry and zero diagonal kill entries at fixed vertices and inside pairs. On two distinct pairs the block is `[[a,−a],[−a,a]]`. If `a ≠ 0`, adjacency entries in `{0,1}` force a perfect matching to be replaced by its opposite. This gives `K = G^Q`; swapping the pairs in `S` changes `Q` by the cut `δ(S)`, component by component. PM does **not** assert that an arbitrary isomorphism is a partial swap.
- **QD(b)** ([quotient_descent C1.1, C1.3–4](deep/quotient_descent/notebook.md)): no gap found. At size `n−2`, invariant complements are either two fixed points or a single pair. Under signed asymmetry (CO) at `i`, C1.1 excludes two fixed points by their smaller fixed-point count and makes any qualifying pair-deletion isomorphism equivariant. For a different pair `j`, this would identify the decorated quotient deletions. Their equal principal minors and deleted walk totals give equal squared walk series by `W_v² = R_vv (N − N_{−v})`; positive constant terms and H1 then force `j = i`. Thus the G-count is one and the K-count is zero or one; FPK forces one. CO gives an equivariant isomorphism, **not** necessarily a cut. Unsigned rigidity `Aut(D̄−i) = 1` makes the induced quotient map the identity, so `Q` restricts to a cut on `M−i`. No connectedness assumption on `M−i` is needed.

**Impact.** [pinned_pair_sep C1.14–15](deep/pinned_pair_sep/notebook.md) assume unsigned rigidity at the chosen pair; neither substitutes CO for it. No change indicated to their uses of PM or QD(b). C1.15 additionally uses the closed-walk tie `(R_cl)`; C1.14 does not. The referee took `(R)`, `(R_cl)` and the induced Kelly count as inputs, not new conclusions. This was not a review of PM⁺, all 42 claims, or ML. No Lean verdict.

## Astra refuter pass

Four independent `red-team` workers (`openai-codex/gpt-6.2-astra`) reviewed the original arguments, one per foundation. None found a gap in FPK, PM for aligned hypomorphs on `n ≥ 3`, QD(b) with unsigned rigidity, or E/E-set and the repaired E′. Three boundaries matter for reuse:

- **FPK is parity, not equality.** Take `τ=(12)(34)`, with edges `12,34` in G and `13,24` in K. Every single deletion in either graph is an edge and an isolate. Both graphs admit τ, but the counts of τ-invariant subsets inducing an edge are **2 and 0**. This attacks exact counts under bare FPK, not QD(b): C1.4 separately excludes competing deletions before it uses parity.
- **PM uses the order bound but not the corank bound.** In the diameter-two `walk_degree_corank_one` Lean file, `hr1` and `hr2` (lines 426–450) derive the row identities from aligned card isomorphisms before the corank premise is used. At order two the edgeless graph and the single edge have identical singleton cards, and τ swapping their vertices satisfies H1 for the edgeless graph, but there is no matching block to flip. The explanation of integrality in `t2` now distinguishes sign compatibility from the requirement that a flip be complete.
- **Signed rigidity alone cannot turn a local equivariant map into a cut.** For a decorated matching graph take triangles `012` and `034`, with inner edges marking pairs `1` and `3`. Its only nonidentity unsigned symmetry exchanges the triangles. Give them opposite cycle signs: no nonidentity symmetry stabilizes the switching class, but exchange carries it to a class differing on both cycles. This is a local example, not an aligned hypomorph of a full graph. The unsigned hypothesis used in C1.14–15 rules out this ambiguity.

The extension referee also recovered the E′ witness above. Adding a common universal vertex fixed by both automorphisms gives a connected witness with a nonempty ordinary-neighbour test. `t4` now restricts E-name to vertices of the card. Neither clarification changes the pinned E-set argument in C1.1. The converse in the unnumbered SEP remark after C1.1 was already withdrawn in round 17; it is not a new failure. This pass did not review all 42 claims or address ML itself.
