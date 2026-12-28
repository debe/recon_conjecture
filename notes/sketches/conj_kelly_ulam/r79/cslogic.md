# Round 79, cross-field thinker: theoretical computer science and mathematical logic

Status: **nothing checked, nothing submitted, no idea survives the five filters.** No gate, desk
write, git or borg message; no tracked file edited. Tags: **[ms]** = what an openai/math
manuscript says (UNVERIFIED, their `review: unchecked`); **derived** = my paper argument,
unreviewed; **script** = one run on small random graphs (encoding test, not evidence for the
conjecture); **[local]** = `lake env lean` exit 0 this session. 2026-12-28.

Notation: `G`, `K` on `V`, `σ`, card maps `f_z : G − z ≅ K − σz`; closed card map `F_z = f_z ∪
{z ↦ σz}` (a bijection that is an isomorphism off `z`); `ĝ_zw = F_w⁻¹ F_z ∈ Sym(V)`
(`comp f z w` of round 77 on closed maps); `a = ĝ⁻¹ w`, `b = ĝ z`.

## 0. Verdict

- Seven manuscripts read for the mechanism of the proof (§1). Each mechanism turns unrelated
  local solutions into one global object by spending a resource (§2). **The deck has none of
  these resources**, and in each case the first step that needs it is exactly the two-deletion
  transport step. Exact failing steps in §3.
- Four things were derived on the way (§4). Each is either a conditional gluing criterion whose
  hypothesis nothing forces (S1, by the standard of round 77 `iso_iff_comp_one` and round 30
  `extensionAtMin_iff` a restatement), or Kelly-level (S3), or already mined (S2), or a no-go
  (S4). None is proposed.
- One formal artifact: the statement probe for S1, with its bijectivity helper compiled
  **[local]**, and a script that checks the encoding (§5). It is a near miss, not an idea.

## 1. Manuscripts read (all under `/home/db/repositories/math/preprints/`, UNVERIFIED)

Catalogue: `overview.tex` lines 293–380 (families 102–142, 378–380) and 582–594 (240–245), all
entries read. Chosen by mechanism, not topic. Depth is stated per item.

| # | Family | Folder (`…/build/sections/`) | Read |
|---|---|---|---|
| M1 | 241 Turing-degree rigidity | `Rigidity-of-the-Turing-degrees-September-24-2026` | `introduction.tex` whole; `recovery.tex` Prop. recovery and the start of its proof; `rigidity.tex` proof of the theorem |
| M2 | 104 mean-payoff parity games | `Mean-payoff-parity-games-in-quasipolynomial-time-October-5-2026` | `01-introduction.tex`; `03-strategies.tex` Lemma "Strategy combination" with proof |
| M3 | 243 witnessed symmetric choice | `Witnessed-symmetric-choice-is-strictly-stronger-than-choiceless-polynomial-time-with-counting-September-24-2026` | `00-introduction.tex` whole (strategy level; `grid:transitivity` not opened) |
| M4 | 244 Partition Principle | `The-Partition-Principle-does-not-imply-Choice-September-24-2026` | `introduction.tex` proof strategy; `figures/moved-generic-transport.tex` |
| M5 | 240 eventual categoricity | `Eventual-Categoricity-for-Abstract-Elementary-Classes-September-24-2026` | `01-introduction.tex` history and proof overview (strategy level) |
| M6 | 142 deterministic factorization | `Deterministic-Polynomial-Factorization-over-Prime-Fields-October-4-2026` | `00-introduction.tex` lines 140–240 (strategy level) |
| M7 | 131 switch chain | `Polynomial-Mixing-of-the-Switch-Chain-for-Every-Graphical-Degree-Sequence-September-25-2026` | `introduction.tex` proof strategy; `triples.tex` Prop. `tri:gap` |

Proof level: M1, M2. Strategy level only: M3–M7. Not read: 245 (normalization), 136 (PCP for
PPAD), 124 (scheduling), 111 (matroid prophet), 129 (two-way automata); the last is used below
only as the textbook crossing-sequence argument, not as a reading of that manuscript.
Families 133, 122 and 243's CFI side were assessed in sweep C (round 73) and are not repeated.

## 2. Mechanisms, field-neutral, with the resource that pays

- **M1 [ms].** An unknown structure-preserving bijection `π` is shown to fix a point `t` by
  recovering `t` from finitely many `π`-values at combinations of `t` with *generic* auxiliary
  points; the auxiliaries are then removed because, on a comeager set, they carry no information
  about a fixed target. The conclusion is one-sided (`π⁻¹(a) ≤ a`); the class of maps is closed
  under inverse, so antisymmetry upgrades it to equality. Pays: genericity (Baire category) and
  an order with antisymmetry.
- **M2 [ms].** One strategy per start vertex is merged into a single strategy by restarting a
  local strategy whenever play enters its region. Pays: a *uniform* bound on the loss of an
  interrupted prefix (`weight ≥ −εt − C_ε`, constants independent of history) and a schedule
  with `O(√T)` restarts, so the restart cost averages to zero.
- **M3 [ms].** An arbitrary choice from a set is legal when automorphisms of the whole input
  that fix the previous choices certify the set as an orbit; candidates are linked by a bounded
  local move followed by a correction around a cycle, and only composites that pass the full
  automorphism test are kept. Pays: honest automorphisms fixing the history.
- **M4 [ms].** Many local bijections that need not agree on overlaps are made coherent in three
  steps: equal cardinalities for each exact overlap pattern, canonical identification of fibres
  under restriction, then an equivariant selection. Pays: restriction maps that are canonical,
  and an auxiliary generic object on which the residual symmetry group acts freely.
- **M5 [ms].** An isomorphism of top objects is built from an isomorphism of the whole boundary
  of a cube of submodels (models at the proper subsets of a finite axis set, commuting maps);
  uniqueness in dimension `k` is paid by amalgamation in dimension `k + 1`. Pays: an independence
  notion (a minimal type with a unique generic extension) and boundary maps that commute.
- **M6 [ms].** Unknown interchangeable objects are told apart by a canonical datum whose values
  cannot all be equal for an arithmetic reason (scores of an antisymmetric orientation when the
  number is even; one more power of `1 − σ` than a lattice valuation allows). Pays: a
  non-divisibility.
- **M7 [ms].** A global gap is obtained from gaps of local averaging operators on overlapping
  triples plus control of disjoint pairs. Pays: (near) commutation of disjoint local updates.

## 3. Running each on the step "the `f_z` become one map": where it fails

- **M1.** The finite analogue of "generic auxiliary" does not exist: every vertex of a
  diameter-2 graph interacts with every other, and the avoidance lemma has no counterpart
  (no meagre set). The one-sided half survives only as a remark about parameters: a proof of
  `p(K) ≤ p(G)` for every hypomorphic pair makes `p` reconstructible. That is an invariant
  (dead). For maps, one-sided means a bijective homomorphism `G → K`, which with equal edge
  counts is an isomorphism; its count is the spanning count `s(G, K)` of Kocay's lemma
  (rounds 53, 71–72). Fails at: producing the bijective homomorphism.
- **M2.** "Restart" is switching from `F_z` to `F_w` on a region; this is S1 below. The paying
  resource would be a uniform bound on the cross defects of a switch. For card maps the defect
  of a switch across a cut `S` is the number of cross pairs where `G.Adj (ĝ x) y ≠ G.Adj x y`;
  an exact isomorphism needs it to be zero, and small total defect is already automatic
  (`F_z` alone has defect in one star) without giving an isomorphism. Fails at: no stability
  statement "few defects ⇒ isomorphic"; at star level that statement is the conjecture.
- **M3.** A card map is a partial witness. The legality condition "the witness fixes the
  history" fails at the second choice: after `z ↦ σz`, a card map `f_w` need not send `z` to
  `σz` (a non-still vertex, round 77 `odd_still_iff`). Individualising `z` does not preserve
  hypomorphism: `(G, z)` and `(K, σz)` are hypomorphic as coloured graphs iff `z` is still.
- **M4.** Step 2 fails: restriction from `G − z` to `G − z − w` has no canonical counterpart
  in `K`, because `f_z(w) ≠ σw` in general (the two-card wall of round 75). Step 3 is not the
  obstruction: with asymmetric cards the residual group is trivial and the family is still
  incoherent.
- **M5.** `G` is the amalgam of `G − z` and `G − w` over `G − z − w` up to one bit (the pair
  `zw`, fixed by the edge count). The deck gives the two faces but not commuting boundary maps;
  the manuscript's "boundary isomorphism" hypothesis is exactly a pair of card maps agreeing on
  the 2-card. No independence notion is available to trade dimension for uniqueness. The
  abelian-obstruction arguments of the model theory of 3-uniqueness (not in this manuscript;
  UNVERIFIED) are cocycle statements and die with round 14 Prop. 2.3 (always a coboundary in
  `Sym(V)`, no group). Extension of partial automorphisms to a larger finite graph (Hrushovski)
  was already found vacuous without a bound (round 14, `t4.md`).
- **M6.** Sign of `ĝ_zw`: `sgn F_z · sgn F_w` is a coboundary, so no parity obstruction comes
  from composites alone. An antisymmetric pair datum (compare the rooted cards `(G − z, w)` and
  `(G − w, z)`) is not deck-determined pair by pair; deciding it is again the pair profile
  (round 35, Theorem 10 only for the coarse profile). Stockmeyer pairs exist for both parities
  of `n`, so a parity argument must also use the per-card degree; none was found.
- **M7.** The local-to-global step concerns the fixed space of a sum of projections. For card
  maps the corresponding object is the average `X = (1/n) Σ_z P_{F_z}` (doubly stochastic,
  derived). Jensen for `‖·‖_F` gives `‖E‖² ≤ 4n Σ_z k_z` with `E = Σ_z (F_z G − K)`, which is
  trivially true since each term is supported in one star. Fails at: averaging loses nothing
  detectable (consistent with the dead end "averaging fails").

## 4. What was derived, and why none of it is an idea

**S1 (derived; script; statement [local]). Splice of two card maps across a `ĝ`-invariant cut.**
Let `S ⊆ V` with `ĝ S = S`, `w ∈ S`, `z ∉ S`. Then `π_S = F_z` on `S`, `F_w` off `S`, is a
bijection (needs only invariance; compiled, `spliceMap_injective`). If moreover the cross graph
is constant along `ĝ` (`G.Adj (ĝ x) y ↔ G.Adj x y` for `x ∈ S`, `y ∉ S`, `ĝ x ≠ w`; and the
row of `a` is `ĝ⁻¹`-invariant off `b`), then `π_S` preserves every pair except possibly
`{a, b}`, and equal edge counts fix that pair, so `G ≅ K`. Extremes: the trivial cuts recover
"`F_z` or `F_w` is an isomorphism" (`comp_trace_iff`); in between the criterion is new relative
to rounds 14, 30, 77 (grep of `notes/` for splic, patchwork, Cantor, Bernstein: no hit for
the criterion; not an exhaustive search).
- Filter 1 holds: tournaments break at the pair `{a, b}` (an arc direction is not fixed by a
  count); 3-uniform hypergraphs at the `n − 2` triples through `a` and `b`, and at triples
  meeting both sides; infinite graphs and `n = 2` at the edge count.
- Filter 2 holds: the map is `π_S`.
- **Filter 3 fails.** When a splice exists, `F_z = π_S ∘ α_z` and `F_w = π_S ∘ α_w` with
  `α_z : G − z ≅ G − b` the identity on `S` and `α_w : G − w ≅ G − a` the identity off `S`:
  the two card maps differ from one isomorphism by removal-similarities with disjoint supports.
  Nothing in a non-isomorphic pair forces such a cut, and `∃ σ f z w S, splice` is equivalent to
  `G ≅ K`, the same verdict as `iso_iff_comp_one` (round 77) and the Ille–Kocay conditional
  criteria (round 30). A crossing-sequence pigeonhole would need boundedly many cross-graph
  "states"; there is no such bound.
- Script (`splice_test.py`, n = 5: 300 samples, n = 6: 60 samples, `z = 0`, `w = 1`, all card
  maps, all invariant cuts): 19 772 hypothesis hits, the spliced map is an isomorphism in all;
  10 hits at n = 6 where neither `F_z` nor `F_w` is an isomorphism. So the statement is
  encoded as intended and strictly extends the trivial cuts. It says nothing about forcing.

**S2 (derived). Adjacent-level balance.** In the aligned labelling at `z`, with `A = N ∖ N'`,
`B = N' ∖ N`: for every `d`, `|A ∩ L_{d+1}| = |B ∩ L_d|` (`L_d` the degree-`d` vertices of `G`).
It uses that `σ` preserves degrees (false for tournament scores) and that a deletion changes a
degree by at most 1 (false for 3-uniform hypergraphs). It is the bookkeeping behind the checked
pure-degree and level-half-pure steps; nothing new.

**S3 (derived). Euler-characteristic form of Kelly.** With `Dis(π)` the graph of pairs where a
bijection `π` fails to preserve adjacency, `Σ_{π : G → K} I(Dis(π); −1) − Σ_{π : G → G}
I(Dis(π); −1) = (−1)ⁿ (iso(G, K) − aut(G))` (independence polynomial at −1). It is Kelly's lemma
summed over subsets, so it holds for tournaments too and carries no new input. Invariant: dead.

**S4 (derived, no-go). Monotone potential under rewiring.** The rewiring `G → K` at `z` drops
neighbours of degree `d + 1` and gains equally many non-neighbours of degree `d`; the reverse
rewiring `K → G` has the same shape. So an isomorphism invariant strictly increasing under such
trades would give `p(G) < p(K) < p(G)`. But the class of level-balanced trades is closed under
inverse for arbitrary graphs, so no such invariant exists; monotonicity would have to use
hypomorphism itself. Potential-function arguments on the rewiring are closed off in this form.

## 5. Lean artifact and commands

- Draft: `lean/Recon/Scratch/r79_cslogic/splice_probe.lean` (Mathlib only).
  - `def SpliceCriterion : Prop` — **statement only, a candidate Prop**, truth derived on paper
    and supported by the script; not a theorem.
  - `def spliceMap`, `theorem spliceMap_injective` — whole proof compiles; axioms `propext`,
    `Classical.choice`, `Quot.sound`.
- Command: `cd lean && borg schedule run --label r79cslogic -- lake env lean
  Recon/Scratch/r79_cslogic/splice_probe.lean` → `status=0`, no errors, no warnings (second
  run; the first had two deprecation warnings, fixed).
- Script: `lean/Recon/Scratch/r79_cslogic/splice_test.py` (`python3 splice_test.py`, about one
  minute). Output: `n=5: hypothesis hits=17244, spliced map not an isomorphism=0, hits where
  neither closed card map is an isomorphism=0`; `n=6: 2528, 0, 10`.
- Exact statement of the candidate (binders as compiled):
```lean
def SpliceCriterion : Prop :=
  ∀ (n : ℕ) (G K : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel K.Adj]
    (z w : Fin n) (Fz Fw : Equiv.Perm (Fin n)) (S : Finset (Fin n)),
    z ≠ w → G.edgeFinset.card = K.edgeFinset.card →
    (∀ x y, x ≠ z → y ≠ z → (K.Adj (Fz x) (Fz y) ↔ G.Adj x y)) →
    (∀ x y, x ≠ w → y ≠ w → (K.Adj (Fw x) (Fw y) ↔ G.Adj x y)) →
    (∀ x, (Fw⁻¹ * Fz) x ∈ S ↔ x ∈ S) → z ∉ S → w ∈ S →
    (∀ x ∈ S, ∀ y, y ∉ S → (Fw⁻¹ * Fz) x ≠ w →
      (G.Adj ((Fw⁻¹ * Fz) x) y ↔ G.Adj x y)) →
    (∀ y, y ∉ S → y ≠ (Fw⁻¹ * Fz) z →
      (G.Adj ((Fw⁻¹ * Fz)⁻¹ w) ((Fw⁻¹ * Fz)⁻¹ y) ↔ G.Adj ((Fw⁻¹ * Fz)⁻¹ w) y)) →
    Nonempty (G ≃g K)
```
- Intended use if anyone ever finds a forcing argument: it is the gluing step for a pair of
  card maps that are not individually isomorphisms. The missing lemma, fully quantified, is the
  forcing statement itself: *for every non-isomorphic hypomorphic pair there are `σ, f, z, w`
  and a `ĝ_zw`-invariant `S ∋ w`, `S ∌ z` with cross graph constant along `ĝ_zw`* — which is
  false by S1 (it would give an isomorphism), i.e. the content is the contrapositive: **in a
  counterexample every invariant cut of every composite has a non-constant orbit pair.** That
  is a necessary condition on counterexamples, not a route.

## 6. What a later round should not redo

- The mechanisms of §2 all need one of: genericity, uniform slack under interruption, honest
  automorphisms fixing the history, canonical restriction, independence, a non-divisibility, or
  commuting local updates. A cross-field proposal from these two fields should first say which
  of these the deck supplies. I found none.
- The only graph-specific inputs met were the three already on record: `σ` preserves degree,
  a deletion shifts a degree by at most one, and the last pair is fixed by the edge count.
