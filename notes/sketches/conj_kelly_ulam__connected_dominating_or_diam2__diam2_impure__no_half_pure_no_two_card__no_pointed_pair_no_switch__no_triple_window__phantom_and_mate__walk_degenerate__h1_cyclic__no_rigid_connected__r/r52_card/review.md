# Round 52 red-team review: `r52_card` (R = `…__h1_cyclic__no_rigid_connected__r`, leaf `R__x__rest`)

Reviewer: Opus red team. **Nothing here is checked and nothing was submitted.** This is a
development handoff, not acceptance. I made no desk, gate, git or borg write, and I did not
edit any author file or trusted path.

My files in this directory:
- `review_probe.lean.txt` archives two of my Scratch files (sources in `lean/Recon/Scratch/r52rev/`,
  which is gitignored):
  - `gate_mock.lean` is a gate-shaped child-1 L-file. It defines a mock statement, then the
    draft's helpers with every comment stripped, in namespace `Recon.Checked.L_r52rev_mock`.
  - `rshape.lean` is the reduction shape. It imports only `Mathlib`, `Recon.Basic` and the two
    trusted leaf statement modules.
- `review_witness.py` is a brute-force evaluator for `PinObsYS`, `PinX` and `RigidHub` on a
  short hand-made list of graphs. Its output is in `review_witness.log`.

## 1. Compilation: clean

- The draft `lean/Recon/Scratch/r52/r52_card.lean` has sha256 `e05acf3f…de88`. It is
  byte-identical to `r52_card.lean.txt`.
- I recompiled a copy (`Scratch/r52rev/r52_card_re.lean`). It exits 0 with no errors and no
  warnings. All 15 `#print axioms` lines read `[propext, Classical.choice, Quot.sound]`.
- The statement probe also recompiles, with exit 0.
- There is no `sorry`. There is no local `card`, `ClassReconstructible` or instance.
- The draft imports no leaf proof and nothing circular. The three trusted statement modules
  serve only the consumers.
- `git diff origin/main` (`f01381a`) on `Basic.lean`, `Checked/` and `Statements/` is empty.
- On `origin/main`, every imported dependency is `checked`: `__r__h`, `__p`, `__r__x__pin_x`,
  `found_pinned_parity_reconstruction`, `found_pinned_normal_form` and
  `found_pair_deletion_descent`. The leaf `R__x__rest` and its E twin are `frozen`.

## 2. Claims

| Claim | Verdict | Notes |
|---|---|---|
| `two_card_cut` | **sound** (kernel) | It takes `(S, κ, J)` from the checked normal form at `u` and applies `hY` to exactly that `J`. The `J₂` branch is fed by the checked descent (b), or by `pairIso` + `pinOfCard` + the normal form at `y` when p2 holds. The `Compat` witness comes from `compat_of_offcuts` (`D = S Δ S₂`). No hypothesis is assumed beyond `YCond`. |
| `pinObsY_reconstructible` | **sound** | It goes through the checked `real_of_integral`, `alignedTwist`, `pairIso`, `pinOfCard`, `isoOfGlobalCut` and `reconstructibleOfAligned`. |
| `pinObsYS_iff` (`Iff.rfl`) | **sound; fidelity confirmed** | The inline `rigidAt`, `matching`, `inL`, `obs` and `const` are definitionally `RigidAt`, `apexMatch`, `InL`, `Obs` and `JConst`. |
| `class_text.txt` | **exact** | (1) After stripping, it equals the `PinObsYS` body and the probe body byte for byte. (2) It is 2601 characters, and the child statement is 2641. (3) It contains no Scratch names and no `#` or double quote. (4) `class` occurs only inside `classical`, and the gate regex `\bclass\b` does not match that. (5) It elaborates under `Recon.Basic` alone (the stmt probe, and my `rshape.lean`). (6) My `gate_mock` closes `S_mock := ClassReconstructible (fun n G => <text>)` with `pinObsYS_reconstructible`. That mock statement is elaborated in `namespace Recon.Statements` with only `open SimpleGraph`, so the defeq survives the change of context. |
| `pinObsYS_of_pinX` | **sound** | `P` is unified by `rfl` from the trusted `S_…__pin_x`. This gives PinX ⊆ PinObsYS through `yCond_of_noObs`. |
| `yCond_of_full` (the correction) | **sound** | It is trivial logic. The real content is in `two_card_cut`: a constant star feeds `cut_of_const`, and from there the checked `cut_of_flag`. **The correction is right: a full obstruction (`κA = τA`, `J = L_u`) is harmless.** It is also the part that gives the class real reach (§3). |
| `yCond_of_two_pin`, `pinObsY_or_residual` | **sound** | Both are a `by_cases` on `ResidualPair`. As the handoff says, they carry no information beyond each other. |
| `not_compat_of_link`, `yCond_of_link` | **sound** | They use walk induction on `MOff`. |
| `split_pinObsYS`, `rest_of_rest_pinObsYS(_E)` | **sound** | They are generic splits, stated against the trusted leaf modules by `rfl` unification. |

## 3. Reach: PinObsY ⊄ PinX ∪ RigidHub (an explicit witness meets the D2 metric conjunct)

**Witness G10** (n = 10, graph6 `I{OaSf{Fo`):
- **Vertices and edges.**
  - The net: the triangle 0,1,2 with pendants 0–3, 1–4, 2–5.
  - 8 ~ 0..5.
  - 9 ~ {3, 4, 5, 6, 7}.
  - u = 6 ~ {1, 4, 7, 9} and τu = 7 ~ {0, 3, 6, 9}.
- **τ and κ.** τ = (0 1)(3 4)(6 7), and κ = (0 1 2)(3 4 5) on X = G − {6, 7}.
- **The full obstruction.** A = N(7) ∩ X = {0, 3, 9}, and κA = {1, 4, 9} = τA. Hence
  J = {0, 1, 3, 4} = L_u.

Brute force (`review_witness.py`; for faithfulness see its docstring):
- Aut(G) = {id, τ}, and H1 holds for τ.
- At u = 6, p1 and p2 hold. The obstructions are exactly ∅ and the full set, so YCond holds
  and **G10 ∈ PinObsY**.
- **G10 ∉ PinX.** p3x fails at 6 and 7. At 0 and 1, p2 fails. At 3 and 4, p1 fails.
- **G10 ∉ RigidHub.** There are only three moved orbits, {0,1}, {3,4} and {6,7}, and every
  L_v spans two of them. A chain between those two orbits needs a rigid u' outside the orbits
  of u, a and b, and no such u' exists.
- **D2 metric holds.** diam G = diam Gᶜ = 2.
- **Leaf membership is unknown.** I evaluated only the metric conjunct of `R__x__rest`, plus
  ¬PinX (and so ¬Pin) and ¬RigidHub. The other negated conjuncts were not evaluated.

A 9-vertex variant, G10a (no 9, no 6–7), is also in PinObsY ∖ (PinX ∪ RigidHub), but it is not
D2. So **the split is not worthless at the class level**. The reach comes from the
**one-card full-obstruction correction**, not from the second card.

**The y-branch (second card).**
- There is no short argument that it is contained in PinX ∪ RigidHub. Two degenerate branches
  do collapse, though:
  - **(a)** If a rigid moved y has L_y ∖ orb(u) empty, or L_y inside one orbit, then `const y`
    is automatic. In that case RigidHub holds at y (the ∀ is vacuous, or the chain stays in
    one orbit).
  - **(b)** If p2 holds at y and every obstruction at y is constant, then the y-branch is free,
    but the graph is already in PinX (every obstruction at y empty) or in PinObsY via u := y
    (yCond_of_full at y).
- So the second card adds new members only when p2 fails at y, or when y has non-constant
  but incompatible obstructions.
- I tried three quick graphs with the y-branch active (`/tmp`-scratch `yfail.py`, not
  archived; extra moved orbit {9, 10}). All of them used a witness y and were PinObsY, but
  they were also in PinX at another vertex, or in RigidHub.
- **No witness for the y-branch beyond PinX ∪ RigidHub ∪ FullObs**: unknown.

**Vacuity.**
- YCond is not trivially false (G10).
- InL does not force J = ∅ (G10's J is full).
- Compat is satisfiable whenever J₁ does not separate two L_u ∖ orb(y) vertices in one
  component of `MOff u y`. Given (D, α, β), the J₂ is determined and is InL.
- The `∀ J₂` quantifier is the right strength. I found no way in which YCond is trivially
  true.

## 4. PinResidual / S_pin_residual

- It is an **open class statement, openly labelled**. It is not disguised as a lemma: it is
  literally `ClassReconstructible PinResidual`.
- It is **not a sub-obligation of the leaf**:
  - PinResidual is not intersected with `R__x__rest`;
  - leaf ∧ ¬PinObsY also holds graphs with no doubly pinned pair, and PinResidual says
    nothing about those.
- It must not be counted as progress, and the handoff does not count it.
- **The hand remark is plausible.** I checked the steps by hand:
  - K₁ − u ≅ G − u via κ₁ ∪ {τu ↦ τu}, because N_K₁(τu) ∩ X = A Δ J₁ = κ₁A;
  - K₁ − τu is handled the same way, via τκ₁τ;
  - the edge-wise check that star(u, J₁) Δ star(y, J₂) = δD matches the five Compat clauses
    (the {i, j} edge is the α ↔ β clause);
  - K₁ = K₂ ⊕ δD ≅ K₂ by the sheet swap on D, since τ stays an automorphism of K₂
    (`twist_inv`);
  - K₂ − y ≅ G − y via κ₂.

  So four shared cards is plausible. NOT compiled, and it does not show that K₁ ≇ G or that
  PinResidual is non-empty.

## 5. Recommendation: reduce (sound and cheap; witnessed class-level gain; leaf gain unknown)

Reduce `R__x__rest → {pin_obs_y, rest}`, and do the same for the E twin.

- **Child 1** (`pin_obs_y`): `Recon.ClassReconstructible (fun n G => <class_text.txt>)`, 2641
  characters.
- **Child 2** (`rest`): `Recon.ClassReconstructible (fun n G => (<leaf body verbatim>) ∧ ¬ <class_text.txt>)`.
  It is 19386 characters for D-cyc and 19414 for E-cyc, both ≤ 32000. It is not textually the
  parent, and it does not refer to `S_parent`.
- **R-file.** `rshape.lean` proves `C1 → C2D → S_…__r__x__rest` and `C1 → C2E → S_E…__r__x__rest`.
  It compiles (exit 0, standard axioms), from trusted imports only.
- **Id lengths** (`desk.MAX_ID_CHARS = 236`):

  | | D-cyc | E-cyc |
  |---|---|---|
  | `__pin_obs_y` | 220 | 223 |
  | `__rest` | 215 | 218 |

  All are OK. Grandchildren of `__rest` will sit at about 224 or more, so use short slugs
  later (e.g. `__y`, `__r`).
- **The L-file is feasible.** `gate_mock.lean` compiles: helpers in the gate namespace, final
  theorem on one line, standard axioms. The gate's forbidden regexes report 0 hits on its
  imports + helpers. For the real file:
  - drop all 15 `#print` lines;
  - strip the doc comments, since the word `class` occurs 14 times in the draft's comments;
  - drop the three Statements imports for the consumers, keeping only `S_<child>`;
  - drop the consumer and residual sections.
- **Caveat.** Whether PinObsY meets `R__x__rest` is still unknown. G10 meets only the metric
  conjunct among the conjuncts I evaluated. Child 2 may be no smaller in content than the
  leaf. The witnessed gain comes from `yCond_of_full`. It does not come from the second-card
  branch, which has no witness beyond PinX ∪ RigidHub ∪ FullObs.
