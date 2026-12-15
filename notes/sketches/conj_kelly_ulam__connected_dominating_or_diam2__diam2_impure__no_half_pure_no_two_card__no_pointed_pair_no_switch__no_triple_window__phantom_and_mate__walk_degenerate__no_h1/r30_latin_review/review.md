# Red-team review of the round 30 Latin drafts

Inputs: `../r30_latin/handoff.md`, the Scratch sources `r30_latin{,_descent,_witness,_tournament,_root_candidate}.lean`, and the prior review `../r30_descent_review/review.md` (F1–F5).
Nothing here is checked. These are Scratch drafts and a sketch-level review. No gate, ledger, lease, commit or borg action was taken. No graph enumeration was run.

## Reproduction

- The SHA-256 of all five sources match the handoff table.
- `r30_latin.lean` and `r30_latin_tournament.lean` were recompiled here: both exit 0.
- Probe `lean/Recon/Scratch/<STEP>/r30_latin_review.lean` (SHA-256 `d38fe554…7ef0`) exits 0. Its four `#print axioms` lines list only `propext`, `Classical.choice` and `Quot.sound`. It imports only Mathlib and the checked `L_…__pointed_pair_symmetric`, which is `checked` on `main`. It proves:
  - **`latinCloses_iff_latinFamilyIso`**: the two Props are equivalent by pure translation. `extE` goes one way and `cardOfPerm` (copied) the other. The proof does not use `latin_closes`.
  - **`latinFamilyIso_without_diag_false`**: the injective-diagonal hypothesis cannot be dropped. Take G = K₃ and H = P₃ (0–1–2) on `Fin 3`, with rows `q t = Equiv.subRight t` (a ↦ a − t). Each row preserves adjacency off `t`, the rows are Latin, the diagonal is constantly 0, and K₃ ≄ P₃ (`top_not_iso_P3`, `q_diag_not_injective`).
  - **`latin_order_two_empty`**: at n = 2 no family has an injective diagonal and Latin rows (by `decide`). So `3 ≤ n` hides nothing: the K₂ / 2K₁ pair carries no Latin family, and n ≤ 1 is trivial.

## 1. Fidelity of `LatinCloses`, `LatinFamilyIso` and the root candidate: PASS

- **`LatinCloses`** (r30_latin.lean:371–374) says: n ≥ 3, an alignment σ, card isomorphisms `e t : G − t ≃g H − σ t`, and the filled maps `extE (e t)` pairwise disagree at every vertex. Then G ≃g H. This is the English statement, with the alignment given as a permutation.
- **`LatinFamilyIso`** (421–425) uses permutations `p t`. Its adjacency clause `∀ a b, a ≠ t → b ≠ t → (H.Adj (p t a) (p t b) ↔ G.Adj a b)` is exactly "p t restricts to an isomorphism G − t → H − p t t":
  - p t is a bijection that sends t to p t t, so it restricts to a bijection {t}ᶜ → {p t t}ᶜ;
  - the clause is adjacency preservation on that restriction;
  - conversely, every card isomorphism arises this way through `extE`.

  So the restriction condition is no stronger than card isomorphism.
- **Hidden strength.**
  - Nothing forces n to be small. The hypotheses hold at every n ≥ 3, for example G = H = ⊥ with p t = row t of an idempotent Latin square, which exists for every order n ≠ 2. This is a standard fact, and the handoff's own witnesses cover n = 3.
  - The bound `3 ≤ n` is harmless (see probe 3).
  - **`Function.Injective (fun t => p t t)` is necessary, not cosmetic** (see probe 2). It is the "σ is a bijection" part of hypomorphism. This answers the handoff's open remark at l.288 ("I did not check whether it can be dropped"): it cannot be dropped.
- **Equivalence with `LatinCloses` given `extE`:** compiled in both directions (probe 1). It does not go through the theorems.
- **Root-candidate final theorem** (root_candidate.lean:409): its type is character-for-character the body of `LatinFamilyIso`. PASS.

## 2. Triviality, novelty, and the double count

- **Hand check of the double count** (`latin_two_degree_sigma_iso`, r30_latin.lean:247–349). Fix y ≠ a and c = σy.
  - **Rows and columns.** z ↦ p_z⁻¹(c) is injective, because p_x⁻¹c = p_y⁻¹c = b would give p_x b = p_y b. So Σ_z A_G(p_z⁻¹c, a) = deg_G a. The column z ↦ p_z a is a bijection, so Σ_z A_H(c, p_z a) = deg_H c = deg_G y (by `deg_T0`).
  - **z ∉ {y, a}.** p_z⁻¹c ≠ z because p_z z = σz ≠ σy, and a ≠ z, so `extE_adj` equates the two terms.
  - **z = y.** p_y⁻¹(σy) = y, so f(y) = A_G(y,a), and g(y) = ℓ(a) by (i).
  - **z = a.** f(a) = ℓ(y) by (ii), applied with x = p_a⁻¹σy ≠ a; then g(a) = A_H(σy, σa).
  - **Conclusion.** deg a + ℓ(a) = d + 1 = deg y + ℓ(y), which gives A_G(y,a) = A_H(σy,σa). Correct.
- **Hand check of (i)**, which was also re-derived here.
  - **Low a₀.** {a₀} ∪ N(a₀) ⊆ {z : p_z a₀ is low in H}. For z ~ a₀, `deg_extE` gives deg_H(p_z a₀) + 1 = d + [·] ≤ d + 1.
  - **High b₀.** {z : p_z b₀ is low} ⊆ N(b₀).
  - Columns are bijections, so |L_H| = d + 1, and both inclusions are equalities.
  - (i) then follows by the four-case check on `deg_extE`. Correct.
  - A by-product: N_H(σz) = p_z(L ∖ {z}) and |L_G| = d + 1. The two-degree Latin regime is therefore very rigid.
- **Triviality.**
  - The regular case is classical. Every filled card map of a regular graph is an isomorphism. Ille–Kocay (2008) say so on p. 324, and their Cor. 1.7 is the general form: q_j is an isomorphism iff it preserves degree.
  - The two-degree case is a short but genuine counting lemma. Its matrix reading is ΣP_z = J, so Σ_z(P_z A_G − A_H P_z) = J A_G − A_H J. It is not a restatement and not vacuous.
- **Literature.**
  - I read the whole public scan of Ille–Kocay, *Graph Reconstruction by Permutations*, Ars Combin. 86 (2008) 321–343. It covers pp. 321–343: §1, Lemmas 1.4–1.10; §2, G^{q_iq_j⁻¹} = G^{q_jq_i⁻¹}; §3–4, triples i, j, k; and §5, the conclusion.
  - Every relation there involves two or three maps. **No Latin or all-n family, no averaging over a family, and no two-degree result appears there.**
  - Kocay, JCT B 44 (1988) 187–200: full text not obtained, so **UNVERIFIED**.
  - Novelty is therefore not established. It is only absent from the 2008 paper.

## 3. `r30_latin_descent.lean`: Lean faithful; F2 persists and extends to |D| = 2

- **`support_iso` (1052) and `coherent_min_iso` (1097): faithful and nontrivial.**
  - The restricted family p_t on D → S is built from `maps_D`. Its diagonal is σ restricted to D, which is injective. Its adjacency clause comes from `extE_adj`, and its Latin property from `latin`.
  - `coherent_min_iso` is the strong form: any family, any x ≠ y, MinPair plus Coherent gives G ≃g H. That includes D = ∅, the analogue of Ille–Kocay Cor 1.9.
- **`iso_iff_coherent_min` (1180).** (⇒) uses the trivial witness with D = ∅: the family `cardIso φ`, where MinPair and Coherent are vacuous. (⇐) is `coherent_min_iso`. So "produce a coherent locally minimal pair" as a target includes "produce two equal filled maps".
- **`extensionAtMin_iff` (1206): a restatement in exactly the sense of `legalDescent_iff`.**
  - (⇐) is vacuous: the `¬ Nonempty (G ≃g H)` premise contradicts `ClassReconstructible`.
  - (⇒) carries real content (`globalMin_extends_iso` = `extends_coherent` + `coherent_min_iso`).
  - `ExtensionAtMinAll` (⇐) is equally cheap: `globalMinAll_of_iso` gives D = ∅.
  - The handoff says this honestly (l.209–214). The Prop is a reformulation of the class statement, not a reduction.
- **`globalMin_not_extends` (1151) and `globalMin_support_proper` (1157):** faithful one-line corollaries. With D = univ, `Extends` holds vacuously.
- **F1 is resolved in substance.** The Latin closure handles D = univ directly, so no "strictly smaller" or `hRC` step is needed. The copied docstrings at 808–810 and 852–854 belong to superseded theorems.
- **F2 persists**, and it applies to a wider claim:
  - **F2a.** The copied docstring of `extends_of_inner` (r30_latin_descent.lean:1008–1010) still says "it concerns one card when the support has three elements". That assumes x, y ∈ D.
  - **F2b (concrete flaw in the handoff prose, l.241–243).** "The smallest open instance is support size 3" is not supported. In a nonisomorphic pair, |D| = 0 is excluded (iso, `card_ge_three` branch / `extend_of_source_aut`) and |D| = 1 is excluded (a permutation cannot move exactly one point). So **every** pair with |D| = 2 is automatically `GlobalMin` and `GlobalMinAll`. B1 at such a pair is closed by compiled code only when D = {x, y} (`extends_of_inner`). The other cases:
    - **Exactly one hole in D.** In Ille–Kocay notation, r = q_xq_y⁻¹ is a transposition, so r² = 1 ∈ Aut(G) and the §2 relation holds automatically. With |C_x| = 2 ≠ 1 = |C_y|, Thm 2.7 (p. 330) gives G ≅ H. That is a paper result, not compiled here (see also `notes/literature/r30_fullcard/source.md`).
    - **x, y ∉ D.** This is exactly the case |C_i| = |C_j| = 1 that Ille–Kocay leave **open** (pp. 330–331: "we do not know how to prove this in general"). It exists in isomorphic pairs, for example G = H = ⊥ on 4 vertices with p₀ = id and p₁ = (2 3). No compiled result excludes it in a nonisomorphic pair.

    So the smallest open instance of B1 is |D| = 2 with both holes outside D, and the identification of |D| = 3 with `ThreeCycleBothHoles` (l.241–243 and l.305–307) still assumes x, y ∈ D (F2).
  - **F7 (minor, prose l.217–219).** "a coherent locally minimal pair has support of size 0, or at least 3" cites `card_ge_three`, which needs `hnon`. In a nonisomorphic pair no coherent minimal pair exists at all (`coherent_min_iso`), so the citation is vacuous where it is compiled. The claim is true for every pair, because the |D| = 1 and |D| = 2 branches of `card_ge_three` do not use `hnon`, but that is not compiled as stated.

## 4. Tournament witness: PASS (re-checked by hand)

- **R1**: 0 → {1, 2, 3}, with 1→2→3→1. Scores (3, 1, 1, 1). **R2**: {1, 2, 3} → 0, with the same 3-cycle. Scores (0, 2, 2, 2). They are not isomorphic, because R1 has a score-3 vertex and R2 does not.
- **`tp`** rows are [0,3,1,2], [2,1,3,0], [3,0,2,1], [1,2,0,3].
  - The columns are (0,2,3,1), (3,1,0,2), (1,3,2,0) and (2,0,1,3), all bijections. The diagonal is the identity.
  - I checked all twelve arc images off the hole:
    - card 0: the cyclic triangle maps to the cyclic triangle;
    - card 1: arcs 0→2, 0→3, 2→3 map to 2→3, 2→0, 3→0;
    - card 2: arcs 0→1, 0→3, 3→1 map to 3→0, 3→1, 1→0;
    - card 3: arcs 0→1, 0→2, 1→2 map to 1→2, 1→0, 2→0.
  - The pair is a genuine hypomorphic, nonisomorphic pair with a Latin family.
- **Where the proof breaks.** σ = id sends score 3 to score 0, so the analogue of `deg_T0` fails. The scores (3, 1, 1, 1) also violate `latin_deg_le`, so the break comes no later than the degree alignment, as the handoff says. Strictly, it comes upstream of double-count step 1.
- **Not reviewed.** The "score-preserving" tournament remark (l.268–272) is an uncompiled sketch, and its `n = 2(d+1)` was not checked here.

## 5. Root candidate and the gate's textual rules: lexical PASS, shape needs two mechanical edits

- **Lexical rules.** A replica of `FORBIDDEN_RE` and `FORBIDDEN_WORDS` from `tools/gate.py:47–63`, run as a script (gate itself not run), finds **0 hits**. There are no tabs or CRs, no `set_option`, and the file is 17.5 KB.
- **Imports.** `Mathlib`, `Recon.Basic`, and the checked module (present in `Checked/` and `checked` on `main`) are all allowed.
- **Shape.**
  - Helpers sit at column 0 inside `namespace Recon.Checked.L_found_latin_family_iso`, closed by a named `end` (l.11/407). Inner `def`s are allowed.
  - **As drafted, the file would be rejected.** Line 409 spells out the type instead of reading `theorem Recon.Checked.L_found_latin_family_iso : Recon.Statements.S_found_latin_family_iso :=`, which `shape_check` requires.
  - The file also lacks `import Recon.Statements.S_found_latin_family_iso`, which precheck's appended `example : Recon.Statements.S_… := …` needs in order to elaborate.
  - Both gaps are expected (the step does not exist), and both are mechanical. The step would also need propose, two fidelity passes and human approval.

## Overall

**Established, as compiled Scratch only and not checked:**
- the Latin closing lemma (`latin_closes`, `latin_closes_perm`);
- its two faithful statement forms, which are equivalent to each other;
- `coherent_min_iso`, which removes the induction hypothesis from the descent;
- the equivalence of the class statement with B1 (`extensionAtMin*_iff`). This is a reformulation, not a reduction.

**Not established:**
- any reduction of the frozen leaf;
- the claim that the smallest open B1 instance has |D| = 3 (F2b: |D| = 2 with x, y ∉ D is open, and is the Ille–Kocay open case);
- the identification of |D| = 3 with `ThreeCycleBothHoles` (F2);
- novelty of the Latin lemma (Kocay 1988 is UNVERIFIED);
- the tournament score-preserving sketch.

**Concrete flaws found:**
- F2a (docstring, descent.lean:1008–1010);
- F2b (handoff l.241–243);
- F7 (handoff l.217–219, citation).

All three are prose. No Lean statement was found to be unfaithful, vacuous or circular. The one hypothesis question the handoff left open (the injective diagonal) is now answered by a compiled counterexample: the hypothesis is required.
