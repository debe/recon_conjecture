# Review: GRH-compact determinant avoidance and the ML route (red team)

Status: **sketch-level review**. Nothing here is checked. The external source's GRH and
kernel-audit claims stay **UNVERIFIED**: it was read only. Nothing in it was executed, built
or imported.

Source: `lsernau-grh-lean-72fead1/grh-compact`, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
pinned copy at `/tmp/recon-grh-source.vsIZl7/source/.../grh-compact/src/New/`. The source has
no `.git` directory, so the commit id was taken from the task and not re-derived here.

Verdict: **dead** for the proposed use. `card_mul_sum_det_le` cannot guarantee a
pair-preserving card map. Its bound is provably vacuous for pair-difference columns under
any permutation representation, any finite field and any admissible Θ. Even where the bound
is not vacuous, a nonzero determinant does not imply that pairs are preserved.

## 1. Exact source declarations (source-level inspection only)

`src/New/Heights/OneDeterminant.lean:28-31`, `card_mul_sum_det_le`.

Section variables (l.19-20):
- `{G H k n m}`;
- `[Group G] [Fintype G]`;
- `[NormedAddCommGroup H] [InnerProductSpace ℂ H]`;
- `[Field k] [Fintype n] [Fintype m]`;
- `{u v : G → H}`.

The section variable `b : OrthonormalBasis m ℂ H` is shadowed by the binder `∀ b` and is not
used.

Explicit hypotheses:
- `[Fintype k]`;
- `π : G →* GL n k`;
- `A : Bool → Matrix n m k` (written `_ → Matrix n m k`; `A true` and `A false` are the two
  frames);
- `{Θ}` with `h0 : ∀ s, 0 ≤ Θ s`;
- `hu : ∀ a b, ⟪u a, u b⟫_ℂ = Θ (a⁻¹ * b)`. This is positive type, realised as a Gram
  function;
- `Y`, `hY : 0 ≤ Y`;
- `h : ∀ b, ∀ v ≠ 0, ∑ s with A b *ᵥ v = cond b invTransposeGL 1 (π s) • A b *ᵥ v, Θ s ≤ Y`.

Hypothesis `h` bounds the Θ-mass of the fixer of `A true v` under the contragredient, and of
`A false v` under π, for every nonzero `v : m → k`.

Conclusion:

    card k * ∑ s with ((A true)ᵀ * (π s).1 * A false).det = 0, Θ s
      ≤ 2 * ∑ Θ + card k ^ card m * √(card k ^ card n) * Y

The codomain of Θ is inferred. The proof's `ofReal ∘ _` suggests it is ℝ. The analysis below
holds under either reading.

`src/New/Heights/OneDeterminant.lean:97-99`, `exists_few_translates`.

Hypotheses:
- types `Θ V W`;
- `[AddCommGroup V] [Module ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]`;
- `[Module.Finite ℂ V] [Module.Finite ℂ W]`;
- `{B : Θ → V →ₗ[ℂ] W}`;
- `{η} (hη : 0 < η)`;
- `(h : IsSpread B η)`, defined at l.90-92 as: for every submodule F of W, there is an s with
  `finrank (comap (B s) F) ≤ ((1+φ)/2+η)·finrank V`, where φ = dim F / dim W;
- `[Nontrivial V]`.

Conclusion: there is a `t : Finset Θ` with
`#t·dim V ≤ 5·dim W·log(1+1/η)` and `(1−4η)·dim W ≤ dim ⨆_{s∈t} range (B s)`.

This is complex linear algebra: some translates nearly span W. It says nothing about which
vectors map to which. Spread also fails whenever the group is small. With trivial `Aut(card)`,
the usual case, take F = range B₀. Then the comap is all of V, so spread needs
dim V ≥ (1−2η)·dim W.

`src/New/Endgame/LongForms.lean` (context). `Data.heightLe_volume_rows` (l.39) feeds
`exists_extend_basis_of_span_eq_top` and `one_determinant` (OneDeterminant.lean:129). The
p-adic integrality there is the *hypothesis* `w`: Gram pairings are j-integral. Its output is
a height upper bound on volume ratios, not divisibility of an overlap determinant. All of
this is number-field / GRH machinery with no graph content.

## 2. Hypothesis checks against the proposed graph use

Setup:
- G = Aut(C) for a card C on N vertices (N = 13 in the probe case);
- π is the permutation representation over k = 𝔽_q;
- the columns of `A b` are pair differences e_i − e_j over m disjoint pairs, possibly
  transported by a fixed card isomorphism.

For a permutation matrix P, `invTransposeGL P = P`.

**Gap (1): confirmed, and repairable.** `hu` implies Θ(s) ≤ Θ(1) for all s, by
Cauchy–Schwarz and ‖u a‖² = Θ(1). A nonnegative Θ with Θ(1) = 0 is therefore identically
zero. So the indicator of an isomorphism coset σ·Aut(C) with σ ∉ Aut(C) is not admissible.

This is compiled as `theta_le_theta_one` in the probe. The fix is to anchor: Θ = 1_{Aut(C)}
(positive type) and `A true := P_σᵀ A`. That is a legitimate change of data, not a flaw in
itself. It does not rescue the route, because of gaps (2) and (3).

**Gap (2): decisive, and stronger than suspected.** Let S be the stabiliser of the vector x
and r = [G:S] the length of x's orbit. Then for *every* positive-type Θ (any `u` satisfying
`hu`):

    Θ(S) ≥ Θ(G)/r

Proof (paper). For a coset C of S, `‖∑_{b∈C} u b‖² = |S|·Θ(S)`, and
`‖∑_{b∈G} u b‖² = |G|·Θ(G)`. Cauchy–Schwarz over the r cosets gives
`|G|Θ(G) ≤ r·r|S|Θ(S) = r|G|Θ(S)`.

Take v = e₁ ∈ k^m, so `A b v = e_i − e_j`. Its orbit under any permutation group lies among
the ordered pairs, so r ≤ N(N−1) (≤ 156 < 169 for N = 13). Hence every valid Y satisfies
Y ≥ Θ(G)/(N(N−1)).

The conclusion can force a nonsingular s only when the right-hand side is below q·Θ(G),
which requires

    q^(m+N/2) < (q−2)·N(N−1)

- For q = 3, m = 6, N = 13, this reads 920483 < 156: false. The bound is off by a factor of
  about 5900.
- A scan finds no instance with N ≤ 59, 1 ≤ m ≤ N/2 and every prime power q < 42 (plus
  several larger q). The scan is complete for N ≤ 7: there the left side is at least q² while
  the right side is at most 42q, so only q < 42 matters.
- For N ≥ 8, 3^(N/2) ≥ N² handles every q ≥ 3.
- For q = 2 the factor q−2 is 0.

So the inequality is trivially implied by `Θ{det=0} ≤ Θ(G)` and never excludes "det = 0
everywhere on supp Θ". This holds whatever subgroup or positive-type weight is chosen.

**Gap (3): confirmed.** Take A with columns e0−e1, e2−e3, e4−e5 and B with columns e1−e2,
e3−e4, e5−e0 on six coordinates. Then

    AᵀB = [[-1,0,-1],[-1,-1,0],[0,-1,-1]],   det = −2

That is 1 ≠ 0 in 𝔽₃, although the two pair partitions differ. This is compiled as
`AtB_entries`, `det_AtB` and `det_AtB_F3`.

So even a non-vacuous version of the lemma would only produce a map whose overlap is
nonsingular mod p. That is far weaker than preserving pairs.

## 3. The integer (2-adic) certificate

Let a and b be integer vectors with ‖a‖² = ‖b‖² = K, a·b ≠ 0 and K ∣ a·b. Cauchy–Schwarz
gives |a·b| ≤ K, so a·b = ±K, so b = ±a.

For disjoint-pair frames, Cauchy–Binet gives:
- the squared Plücker norm is det(AᵀA) = det(2I) = 2^m;
- the Plücker inner product is det(Aᵀ P B).

Equal column spans of pair-difference frames force equal pair sets: a vector e_x − e_y in
the span must have y = the partner of x. So the certificate is sound.

It is also *equivalent* to the target. If P preserves pairs, then AᵀPB is 2 times a signed
permutation and det = ±2^m. Requiring "2^m ∣ det(Aᵀ P_σ B) ≠ 0" from deck data is therefore
a restatement of pair preservation, and therefore circular.

The probe example has det = −2 and 8 ∤ −2 (`not_dvd`). That is consistent: the partitions
differ.

**Supply check.**
- Source: nothing supplies it. Everything in the source is over a finite field of size q
  with a (q−2) factor, which excludes q = 2 and gives no 2-power information. The rest is
  over ℂ, or uses p-adic integrality only as an assumed input to height bounds.
- Our checked library (`lean/Recon/Checked/`, 69 files, grep for Matrix, det, ZMod, padic
  and ∣): nothing either. The only determinant lemma is the symmetric-matrix /
  power-series argument in `L_found_orbit_deletion_separation`. It is unrelated: no
  Plücker coordinates, no Cauchy–Binet, no 2-adic valuation, no overlap determinants of
  card maps.
- Kelly-type counting could at best control *sums* of such determinants over card maps. A
  sum divisible by 2^m says nothing about any single term.

## 4. Conclusion and next obligation

**Dead.** The determinant-avoidance lemma is vacuous for pair-difference data under
permutation actions (gap 2, for all q, m, N and Θ). Its strongest possible output
(nonvanishing mod p) does not imply pair preservation (gap 3). The only sound repair, the
2-adic Plücker certificate, is equivalent to the desired conclusion, and neither the source
nor our checked library offers any way to derive it from the deck.

There is no next formal obligation on this route. The obligation that a revival would have to
discharge is:

```lean
-- circular: equivalent to pair preservation, recorded only to show the gap
∀ (G H : SimpleGraph (Fin n)) (hGH : Hypomorphic G H) (pairs ...),
  ∃ σ : card G v ≃g card H w, (2:ℤ)^m ∣ (Aᵀ * permMatrix σ * B).det ∧ (Aᵀ * permMatrix σ * B).det ≠ 0
```

Do not formalize it as a step: it smuggles in the conclusion.

## 5. Evidence classes

- Source-level inspection only: OneDeterminant.lean l.19-31, 88-99, 129-136; LongForms.lean
  l.13-71.
- Locally compiled Scratch probe, not a gate submission:
  `lean/Recon/Scratch/grh_determinant_screen/probe.lean`. Command:
  `cd lean && lake env lean Recon/Scratch/grh_determinant_screen/probe.lean`. It finishes
  with no errors or warnings.
  - `AtB_entries`: the matrix equals the dot products of the stated frames.
  - `det_AtB`: det = −2.
  - `det_AtB_F3`: nonzero over 𝔽₃.
  - `not_dvd`: 8 ∤ det.
  - `theta_le_theta_one`: the Gram-realised Θ peaks at 1.
- Paper only:
  - the coset bound Θ(S) ≥ Θ(G)/[G:S];
  - the vacuity inequality (also scanned numerically in Python; nothing from the source was
    run);
  - soundness and equivalence of the 2-adic certificate.
- Checked results: none.
