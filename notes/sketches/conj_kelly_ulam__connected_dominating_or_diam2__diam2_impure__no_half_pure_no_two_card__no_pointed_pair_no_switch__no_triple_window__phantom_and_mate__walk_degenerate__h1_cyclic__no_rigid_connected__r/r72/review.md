# Round 72 red-team review (line KOCAY)

Status: a review, not a result. Nothing checked, nothing submitted. I made no gate or desk writes,
ran no git or borg commands, and edited no tracked file. `<R>` = this step directory. Leaf =
`<R>__x__rest__r__r__r__r` (frozen). 2026-12-27.

## Reproduction

- Draft `lean/Recon/Scratch/<R>/r72_kocay.lean`, sha256 `d1caa91d…94cea6b6`.
  - It is byte-identical to the archive `r72/kocay/r72_kocay.lean.txt`.
  - Lines 1–4437 are `cmp`-identical to `r71_odd.lean`.
- `borg schedule run --label r72rev -- lake env lean …/r72_kocay.lean` gave exit 0, 0 errors and
  24 warnings. Every warning is at a line ≤ 4437, so the new part has none.
- Review probe: `lean/Recon/Scratch/<R>/r72rev_probe.lean` (the draft plus
  `r72/review_bridge.lean.txt`, sha256 `04a4c586…`). It compiled with exit 0 (log
  `r72/review_probe.log`).
  - `#print axioms` for the 12 key r72 theorems and for the 3 probe theorems shows only
    `propext, Classical.choice, Quot.sound`. There is no `sorryAx`.
- Trusted definitions were read with Read:
  - `Basic.lean`: `Hypomorphic` is `∃ σ : V ≃ W, ∀ x, card G x ≃g card H (σ x)`.
  - `H1` (walk_diag, line 626): an involutive automorphism τ, and every integer f orthogonal to
    all walk vectors and to all degree classes is τ-antisymmetric.
- Leaf text was read with `desk.py status`.

## Verdicts

**1. `kocay_iff`, `iso_iff_kocayDeg`: faithful. There is no H1 and no hidden hypothesis.**
- `CardMap G K z z' f` means `f z = z'` and `f` is an isomorphism from `G − z` onto `K − z'`.
- `kocay_iff`: `f` is an isomorphism `G → K` iff `dg K (f x) = dg G x` for all `x ≠ z`. The
  proof (via `cardmap_adj_iff_deg`) is pure counting.
- `iso_iff_kocayDeg` needs `0 < n`, and the draft states that hypothesis.
- Naming: this is the *mechanism* of Kocay 1984 Lemma 1.5, not the lemma itself. Per
  `notes/literature/card_maps_beyond_counts.md` §1.1, the lemma is the special case where Γ is
  regular, so ambient degrees are constant and preserved for free. The non-trivial part of
  Kocay's lemma is recognising the degree classes, and `kocay_iff` assumes that away. The label
  "exact form" is acceptable; the content is folklore.
- As the handoff admits, `KocayDeg` / `split_iff_kocayDeg` are plain restatements of isomorphism.

**2. `hypo_card_iff_profile`, `still_iff_hits`, `still_pin`: faithful. The correction of the
brief is confirmed.**
- `Hypomorphic` provides only `G − z ≅ K − σ₀z`. Same-index matching is not part of the
  definition.
- No information is lost by this. For any hypomorphism σ₀, `K.comap σ₀` is identically aligned
  and isomorphic to K, so the typed targets carry exactly what the consumer
  `iso_or_pairInv_of_targets` has. That consumer passes `hypomorphic_of_iso G K _ g f` with a
  general isomorphism `f`.
- `hypo_card_iff_profile` (H1 for G, Hypomorphic): `G − x ≅ K − y` iff y has, in K, the walk
  numbers that x has in G.
  - Forward direction: `pseudo_walks` in K, then `hypo_rows`.
  - Backward direction: `hypo_h1`, then `h1_walk_pair` in K, which forces `y ∈ {σ₀x, σ₀τx}`.
  - So σ₀ is determined up to τ on each orbit, as claimed.
- `still_iff_hits` is the first-hit expansion at u, using `del K u = del G u` and the row tie
  from `reattach_walk_twin`. It is correct.
- Remark (derived, consistent with the draft): `u' = τu` is always still, because
  `K − u' ≅ G − u'` through ρ⁻¹ (`reattach_pair_cards`). This is the ingredient the handoff's
  derived formula "z still iff b(ρz) = b(z)" needs for the walks through u'.
- `still_pin` uses no H1 and no deck. It is `pseudo_walks_mat` applied to `del G z`, where the
  isolated row z is harmless. Faithful.

**3. `split_iff_kocayPin`, `oddSplitTarget_iff_kocay`, `mirror_iso_iff`, `mirrorTarget_iff_split`:
all correct, both directions, and non-degenerate.**
- `split_of_cardmap_fix`:
  - `pred_at_hole` legitimately forces the adjacencies `z–u` and `z–w`, by counting over a
    permutation.
  - In the swap case, `f * τ` at the card `τ z` is checked line by line.
- `KocayPin` is equivalent to `Split`, which fails exactly when `K ≇ G` (`odd_iso_iff`). It is
  therefore neither vacuous nor automatic, and it is not weaker.
- `mirror_iso_iff`:
  - `h1_reattach_iff` reduces the question to some α in Aut(G − u) fixing u.
  - `α (τu) = v` comes from `h1_aut_fibre` applied to α⁻¹τ'α. This is valid because τ' is an
    automorphism of `K_M` (`mirror_aut`, case-checked).
  - The point `z = τu` is handled by the `N(v) = G.Adj u (τu)` clause.
- Since they compile, the binder lists of `MirrorSplitTarget` and `MirrorTarget` coincide.
- Both residuals are `def`s with truth unknown, and the handoff reports them as such. No
  statement probe is misreported as a proof.

**4. `hypo_h1`: faithful. One reporting mismatch has been repaired by a compiled bridge.**
- `hypo_h1` gives `H1 K (σ₀ τ σ₀⁻¹)` (via `h1_of_aligned` on `K.comap σ₀`, then `h1_comap`).
- The round-71 obligation 1 as written (`r71/odd/handoff.md` §6) was `H1 K (τ * ρ)`. The r72
  handoff calls that obligation "compiled", but the involution is different. The consumer it
  names, the symmetric form `τ₀ ∈ S'·τ₀ρ·S'`, needs τρ.
- The review probe closes this gap; it compiles, with no `sorry`:
  - `h1_unique`: the H1 involution of a graph is unique, via `h1_aut_fibre` both ways.
  - `tauRho_aut`: τρ is an automorphism of the odd re-attachment (case analysis on P).
  - `hypo_h1_tauRho`: under the hypotheses of `OddTwistTarget`, `H1 K (τ * ρ)`. The proof:
    1. τρ is conjugate to τ by σ = ρ^(t+1), using odd order and τ inverting ρ on all of Fin n.
    2. So `|Fix τρ| = |Fix τ| = |Fix σ₀τσ₀⁻¹|`.
    3. `h1_aut_fibre` gives `Fix(σ₀τσ₀⁻¹) ⊆ Fix(τρ)`, so the two are equal and pointwise
       `τρ = σ₀τσ₀⁻¹`.
- Consequence (immediate from `h1_unique`; I did not compile it as a separate statement): every
  hypomorphism σ₀ in the odd setting satisfies `σ₀ τ σ₀⁻¹ = τρ = σ⁻¹τσ`, so `σσ₀` centralises τ.
  This is a new constraint on σ₀ that the handoff does not use.

**5. `degSep_level_half_pure`: correct, and the polarity is correct.**
- Its conclusion is *text-identical* to the body of the leaf conjunct
  `¬ (∃ u : Fin n, ∀ j : ℕ, …)`. I checked this by a normalized string comparison against the
  `desk.py status` text; the next token after the body is `)) ∧ ¬`. This is a text-level match,
  not a kernel link to `S_<leaf>`.
- DegSep at u makes one disjunct vacuous for each j. So on the leaf no vertex is
  degree-separated: every vertex has a neighbour of degree j+1 and a non-neighbour of degree j.
  The leaf actually excludes more than DegSep, since its body is weaker than DegSep.
- The derived claim "DegSep at z ⇒ DegFaithful at z for every hypomorph" holds. Let a_c be the
  number of K-neighbours of z' with card-degree c. Equal degree multisets give
  `a_{d−1} − a_d = a^G_{d−1} − a^G_d`, and induction from the bottom gives `a_c = a^G_c`, which
  is 0 or m_c. The claim is moot on the leaf.
- §4 bullet 1 (the target conclusion `Split` has the shape of the `∀ g ∃ h` conjunct of the
  negated unique_copy_gluing body, so the leaf asserts non-splitting, never Split) is correct.
- §4 bullet 3 (`hext` in degree form is the last conjunct of the negated `pointed_pair` bodies,
  and the leaf negates the conjunction, not the conjunct) is correct.

## Flaws found

- No concrete flaw in any compiled statement.
- One reporting mismatch: in §0 of the handoff, "obligation 1 compiled" names a different
  involution from the one the round-71 obligation asked for. The review probe closes this
  (`hypo_h1_tauRho`).
- No small-graph search was run: both residuals are instances of the reconstruction conjecture
  (`oddTwistTarget_of_rc`, and the targets are equivalent to them), so a search on n ≤ 13 cannot
  find a counterexample.
