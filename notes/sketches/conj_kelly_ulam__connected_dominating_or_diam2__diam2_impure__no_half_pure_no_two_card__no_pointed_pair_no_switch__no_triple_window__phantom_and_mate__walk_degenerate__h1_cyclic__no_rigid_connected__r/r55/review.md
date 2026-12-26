# Round 55: independent review of the three CutBlocker kills (f2chain, twoprimary, asym)

Reviewer: red team, 2026-12-26. Nothing here is checked. A kill is a triage judgment unless a
negated twin is checked on main; none of the three is one, and none claims to be.

## Reproduction

- Recompiled all four Scratch drafts with
  `borg schedule run --label r55rt -- lake env lean …` (jobs J1592–J1595): `r55_f2chain_vacuity`,
  `r55_twoprimary_group`, `r55_twoprimary_leaf`, `r55_asym`. All exit 0, no `sorry`, every
  printed axiom list is `propext, Classical.choice, Quot.sound`. The sha256 values match the
  archived `compile.log`s, and the `.lean.txt` archives equal the Scratch files.
- Re-ran `witness_w1.py`, `witness_w2.py` and `witness_c18.py.txt`. All pass, with the same
  output as the logs.
- Cited checked dependencies are `checked` on `main`: `found_pinned_degree_parity_cut` and
  `found_pinned_normal_form`. `found_pair_deletion_descent` and
  `found_orbit_deletion_separation` are imported as `Recon.Checked.*`, so the build confirms them.
- New check (scratchpad only): the diameters of the two witnesses. C1.8 (n = 11) has
  diam G = 3 and diam Gᶜ = 2. W1 = X1 × K₂ has diam G = 7 and diam Gᶜ = 2. **So neither G nor Gᶜ
  satisfies the metric conjunct of `RBody`** (`∀ u v, G.edist u v ≤ 2 ∧ Gᶜ.edist u v ≤ 2`).

## f2chain (§6.1): verdict CONFIRMED, with a narrower scope than "chain-level"

- **Fidelity.** The statements match the handoff.
  - `naturality_vertex_only` has the stated hypotheses: arbitrary K, Φ1 constrained only by its
    boundary on K-edges, Φ0 equivariant, every column summing to 1.
  - `identity_vacuous` has no `τ ∈ Aut`, no twist and no card hypothesis. Φ1 is supported on
    G-edges, and the vertex part is `glue0 f` for an arbitrary equivariant `f`.
  - `Q_form_any_family` is the identity `σ_G(N e) = Q(e) + δγ̄` in the `M`/`twist` of
    `CutBlocker`. τ ∈ Aut G is used only there.
  - The modelled identity is the sketch's naturality statement Φ̄^*[σ] = [σ] + [Q]. It is not a
    weaker one.
- **Mechanism.** Re-derived and correct. π^*σ = δρ, so the σ-value of any image chain depends
  only on the boundary, that is, on Φ0. The identity is the general fact that w₁ is natural under
  any equivariant map of odd degree.
- **The sketch's "first lemma" (N supported on fibre defects).**
  - Its σ-level reading is tautological. Holes off Z̃ give σ = 0 identically (closed image
    cycle). The rest sums to Q(Z) for every f.
  - Its only non-tautological reading uses structural defects plus the homomorphism property. That
    reading is a hypothesis on all |Z| holes on Z̃, which is weaker than Lemma T (one orbitwise
    card map).
  - The kill of the line as written stands.
- **Scope correction.** What is supported is the following. *For free τ, the 𝔽₂ chain map glued
  from vertex maps, paired with the voltage class σ (or with anything pulled back from the
  quotient), carries only the endpoint parity.* Not killed:
  - (i) Arguments that use Φ̄_* itself with a canonical choice of corrections (e.g. corrections
    forced to be edges or 2-paths by the homomorphism property). The non-invariance argument in
    (b) assumes free choice of corrections.
  - (ii) Other coefficients (ℤ/4, ℤ). The odd-degree trick is specific to 𝔽₂.
  - (iii) Higher complexes (clique or Hom complexes). The handoff itself marks these UNVERIFIED.
  - (iv) F ≠ ∅. The construction does not start there (`no_sheet_of_fixed`). That makes the line
    *inapplicable* to the fixed-point part of the leaf, not *vacuous* on it; the "only gets worse"
    remark is paper.
  - Recommended wording for the kill list: "w₁-naturality of glued card maps on the free τ-cover
    is endpoint parity". Do not write "chain-level methods dead".
- **Keep.**
  - `vol_eq_pair_bd` and `hole_term_endpoints` are clean general lemmas. Neither has a consumer.
  - `Q_form_any_family` is the right sanity test for any future chain-level proposal: if a
    proposal's identity follows from it, the proposal is vacuous.

## twoprimary (§7.1): kill of the MECHANISM confirmed; one claim OVERSTATED

- **Fidelity.**
  - `QuarterTurnAt` states h g² = τ h in Aut(G − D), i.e. g² is conjugate to τ|. It is used only
    at τ-invariant D, which is a reasonable reading, since τ has no image in Aut(G − u) for a pair
    vertex u.
  - `TwoPrimaryCandidate` is the body of `CutBlocker` plus `NoQuarterTurn`.
  - `twoPrimaryCandidate_of_cutBlocker` is trivial, as advertised.
  - `pinned_no_odd_cut` is the checked statement with a stronger hypothesis (κ = 1 implies the
    parity condition). It is correct.
  - `rbody_odd_kappa` is a push-negation of the leaf conjunct ¬PIN. It is correct, and it is not a
    new fact.
  - `conj_or_klein` is correct. In the even case the witness w = τρ^c is a reflection commuting
    with τ, conjugate to τ or to θ, so the failure of the dihedral correction is a Klein four
    ⟨τ, w⟩, not ℤ/4 with square τ.
  - `klein_witness` exhibits K₂ ⊔ 2K₁ of exponent 2 with no intertwiner.
- **Supported.**
  - The §7.1 dichotomy "no quarter-turn ⟹ Lemma S plus the normal form close it" is false as a
    mechanism. The correction step fails exactly at a Klein four (compiled, abstract).
  - At QA + card-pinned pairs the checked normal form makes the obstruction odd. In R, such pairs
    always carry an odd κ ≥ 3 (by ¬PIN). So "primes are backwards" is a correct reading of
    `found_pinned_normal_form` / `found_pinned_degree_parity_cut`, **restricted to pinned QA pairs**.
  - It is not a statement about fixed holes (Klein or any order) or about unpinned pairs (O2).
    The handoff's table says this correctly.
- **Overstated: "every single-card form of the lemma is false" (point 4).**
  - The only scripted witness (C1.8) has diam G = 3. It and its complement are both outside the
    `RBody` metric clause. The other two profiles are hand arguments with no check of the metric
    clauses (the handoff admits this under "Unclear points").
  - Corrected: single-card forms are false **without the diameter-2 clauses**. Inside D2H1 (the
    class that `rbody_of_not_reconstructible` shows is the real one), no single-card form has
    been refuted.
- **Open.** The all-cards conjecture (`TwoPrimaryCandidate`, a counterexample needs a quarter
    turn) is neither refuted nor tested. "Dead" should read: *no tool and no reduction; the
    conjecture is untested and restricts to a subclass that contains every known obstruction
    profile*. That is a priority judgment, not a refutation.
- **Keep.** `equivariant_or_klein` is a hypothesis-free form of Lemma S (3). Its consumer is the
  untried QD sub-route 3 named in the handoff. It is the one artifact of this line with a plausible
  use.

## asym (§7.2): OVERSTATED (the witness is outside the leaf's class)

- **Fidelity.**
  - `COAt`, `RigidAt` and `BetaAt` match the checked descent's hypotheses.
  - `beta_of_co` is a direct wrapper of `found_pair_deletion_descent` (a).
  - `quot_rigid` wraps `found_orbit_deletion_separation`.
  - `cuts_of_two_co` composes these with `DoubleCO`. It is sound, and it uses card maps as maps.
  - `ProfileEmptyCandidate` has real H1 + τ ∈ Aut + cyclic M ⟹ ∃ pair orbit with CO.
- **The W1 script faithfully refutes `ProfileEmptyCandidate`.**
  - The rational rank of the walk and degree vectors is 6 = dim Fix τ, so the real span condition
    and the integral H1 both hold.
  - M is computed on the representatives 2i < 2i + 1, which agrees with `fromRel`.
  - CO fails at all six orbits, because each X1 − v has a nontrivial automorphism and its lift
    commutes with τ.
  - W2's claims are trivially right (t_a swaps 0 and a), and the script confirms Aut(B) = 1.
    W2 fails H1, so it bears only on the "finiteness" remark.
- **The flaw (exact).** `ProfileEmptyCandidate` omits the metric conjuncts of `RBody`.
  - W1 has diam G = 7, and its complement fails the same clause in reverse, so W1 ∉ RBody and
    W1 ∉ D2H1.
  - The handoff's headline "no G-only lemma of the form 'H1 ⟹ some orbit off T has a usable
    (CO / rigid) deletion' is true" is true only for the H1-only hypothesis set. The conclusion
    "W1 shows the complementary case is non-empty at the G-only level, and that is where the core
    sits" likewise does not transfer to the leaf.
  - The leaf needs the lemma only on D2H1 graphs (`rbody_of_not_reconstructible`). On D2H1 the
    G-only statement "some pair orbit is CO" is **open**.
  - Lifts of minimal asymmetric quotients (diameter ≥ 3 for X1) do not obviously survive the
    diameter-2 constraint. The obvious K₂,₂ / inner-edge decorations change the deletion
    automorphism groups, so W1 does not transfer for free (not searched, per rules).
- **Corrected scope.**
  - Dead: porting Schweitzer–Schweitzer (method argument; the paper was read in full by the
    thinker, and I did not re-read it). Also dead: the H1-only G-only lemma.
  - Open: `ProfileEmptyCandidate ∧ D2H1` (equivalently with `RBody`). This is a cleaner G-only
    target than the line's original lemma, and its only known counter-model is outside the class.
  - `BetaGlueResidual` is correctly described as a special case of the leaf, not a reduction.
- **Keep.**
  - `cuts_of_two_co`: a compiled signed two-orbit descent with no unsigned rigidity. Its consumer
    would be a signed TwoRigid side class, and its intersection with the leaf is unknown.
  - `beta_of_co` and `quot_rigid` are reusable wrappers.

## Summary for the coordinator

| Line | Verdict on the kill | Strongest supported kill | Still open |
|---|---|---|---|
| f2chain | confirmed | w₁/σ-naturality of glued vertex maps on free τ-covers is automatic (compiled, any f, any K) | canonical-correction Φ̄_*, ℤ/4 or ℤ coefficients, higher complexes; F ≠ ∅ never addressed |
| twoprimary | mechanism kill confirmed; point 4 overstated | correction failure is Klein, not ℤ/4 (compiled); pinned QA obstruction is odd (checked) | `TwoPrimaryCandidate` untested; single-card forms not refuted inside D2H1 |
| asym | overstated | S–S method does not port; H1-only G-only profile lemma false (W1, script) | the same lemma under D2H1/RBody: W1 has diam 7, outside the leaf |

Neither overstatement resurrects a proof route by itself. It only means that the kill-list
entries must carry the hypothesis set. Suggested entry for asym: "W1 kills the profile-emptiness
lemma without diameter clauses". Any revival of §7.2 should start from `ProfileEmptyCandidate`
with the D2H1 conjuncts added, and test first whether some D2H1 decoration of a minimal
asymmetric quotient keeps CO failing everywhere.
