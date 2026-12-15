# Round 31 B1 — López difference classes do not transfer directly

**Disposition:** concrete premise failure for the graph-as-relation comparison,
even with the actual maps of *every* vertex card. No B1 reduction or proposed root.
Started 2026-12-15 12:53:31 UTC; read-only lease checks observed `debe/r31-b1-bridges`.

## One structural lemma from primary text

J. G. Hagendorf, G. López and C. Rauzy, “Caractérisation des classes de
(≤ 3)-hypomorphie à l’aide d’interdits,” *Proyecciones Journal of Mathematics*
32(2) (2013), 91–105, [DOI](https://doi.org/10.4067/S0716-09172013000200001),
[journal PDF](https://www.revistaproyecciones.cl/index.php/proyecciones/article/download/1119/1159).
**Read:** definitions and common-interval statement in §1, pp. 92–93; the
use of differences in the tricolour-flag sublemma on pp. 94–95; bibliography
pp. 103–104. The particular statement is the unnumbered sentence following
“On appelle duale…” on p. 93: “les classes de différence de relations
≤3-hypomorphes sont des intervalles.” The 2013 authors cite their [1],
G. López, *L’indéformabilité des relations et multirelations binaires*,
*Z. Math. Logik Grundlag. Math.* 24 (1978), 303–317,
[DOI](https://doi.org/10.1002/malq.19780241905). The original publisher returned
403; the 1978 text and its original proof are **UNVERIFIED**. I followed E1
through Ben Brahim–Sayar (2025), whose §2.6 and Lemma 3.20 give the definitions
and a multiposet version; the statement used here is the **binary-relation**
version in Hagendorf–López–Rauzy, not the multiposet specialization.

**Exact statement.** Let `R,S` be reflexive binary relations on the same set
`V`. For **every** `A ⊆ V` of size at most three, suppose there is an
isomorphism `R|A ≅ S|A` (it can permute `A`, and the isomorphisms for different
subsets need not be coherent). Join `a,b` in a difference path when their
oriented pair is reversed: `R(a,b) ≠ R(b,a)`, `S(a,b)=R(b,a)`, and
`S(b,a)=R(a,b)` in the paper’s two-valued convention. Each class `I` of
connectivity by these steps is an interval of both relations. In particular,
for `a,b ∈ I` and `w ∉ I`, `R(w,a)=R(w,b)` and `R(a,w)=R(b,w)`, and likewise
for `S`. The common version follows by symmetry of the premise and reversal
steps. The paper does not put a finiteness hypothesis on the base in this clause.

**Proof idea (local derivation, not an attribution to the unread original).**
The two-point premise fixes each pair type, so outside a class both ordered
bits of each cross pair are unchanged. For a reversed `a,b` and external `w`,
the isotype of the **same** triple `{a,b,w}` now forces identical incidence
from `w` to `a,b`. If both outside pairs are neutral, the unique orientation
reverses and its endpoints must swap, so the neutral labels must coincide.
If exactly one is oriented, reversing `a,b` exchanges a directed two-step
path with a peak in the oriented part. If both are oriented and the incidence
is not uniform, reversing `a,b` exchanges a cyclic and a transitive triple.
Propagate the resulting equalities along a finite difference path. Formalizing
the relational clause looks small-to-medium: a three-point permutation case
split then `Relation.ReflTransGen` induction. It is not a missing Mathlib API
that prevents its use in B1.

## Exact mismatch with B1

For the actual family `e t : Recon.card G t ≃g Recon.card H (σ t)`, put
`p_t = extE (e t)` and `K_t = H.comap p_t` on **source** labels. The actual
restriction of card `t` to a survivor subset `A` has target `p_t '' A`,
not `σ '' A`, and not `p_s '' A` for another card `s`. Thus `K_t` agrees
with `G` away from `t`, and `K_x,K_y` agree on subsets avoiding **both** holes.
There is no inference to isomorphisms on the remaining same-labelled subsets.
In fact the direct application fails already at size **two**:

- Encode a simple graph as the reflexive relation `a=b ∨ G.Adj a b` (adding
  all loops is just the paper’s convention). A same-labelled two-point
  isomorphism preserves the single undirected edge bit, even if it swaps the
  endpoints. Consequently the ≤2 premise is exactly labelled graph equality.
  Comparing `G` to `H` pulled back by **any** fixed relabelling therefore
  cannot supply this premise in a nonisomorphic pair.
- Comparing the two frames `K_x,K_y` instead does not help. They are always
  isomorphic as unlabelled graphs, but ≤2 would make them **equal**. For
  distinct holes, the common graph then agrees with `G` except possibly at
  `{x,y}`. Its degree at `y` is the aligned degree of `σ y` in `H`, which
  equals `G`'s degree at `y` by `deg_T0` (`3 ≤ n`). This forces the last edge
  bit and `G ≃g H`. Hence the exact ≤3 premise is **incompatible** with B1’s
  nonisomorphism premise for these comparison graphs, not merely unprovided.

These are three different objects:

1. **López difference classes:** components of orientation reversals. In the
   reflexive encoding above the probe's reversal-path classes are all singletons,
   *even if the graphs differ*. The paper introduces difference classes under
   the ≤2 premise; for unequal symmetric graphs that premise fails. The
   unconditional singleton identity is therefore about the probe's extended
   definition, not an application of the source theorem.
2. **`Dfin e x y`:** the source vertices where `p_x a ≠ p_y a`, regardless
   of whether any edge changes. This is the source disagreement of functions,
   not a relation on vertex pairs. No identification with a class in (1).
3. **`K_x △ K_y`:** the graph of adjacency discrepancies. An edge meets a
   hole `{x,y}` and also has an endpoint in `Dfin`, by `pull_mismatch_hits`;
   these necessary conditions do not identify its components or give an
   interval property. The E1-cited Dammak–López–Pouzet–Si Kaddour preprint,
   [arXiv:math/0601118v1](https://arxiv.org/abs/math/0601118), §2.1, PDF p. 4
   (read), uses a Boolean sum for symmetric graphs, but still assumes
   comparisons on the same labelled subsets. It is not the reversal-path lemma.

An orientation gadget whose undirected adjacency is read from the isotype of
an individual pair encounters the same ≤2 obstruction. A gadget that hides
adjacency from pair isotypes would need a new argument both to furnish the
same-triple premise from actual cards and to turn its intervals into a map
`G−z ≃ H−σ z` fixing the specified exterior images *in H*. No such bridge
is supplied by the cited clause. An interval statement by itself is not a
partial-map extension theorem in that fixed target graph.

## Lean artifact and B1 consumer

Main local obligation (full type; `asRelation`, `SameHypLE`, `pull` defined in
[the archive](difference/source.lean.txt)):

```lean
∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)),
  3 ≤ n → ∀ (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t)) (x y : Fin n),
    x ≠ y → ¬ Nonempty (G ≃g H) →
      ¬ Recon.R31Difference.SameHypLE 3
        (Recon.R31Difference.asRelation (Recon.R31Difference.pull e x))
        (Recon.R31Difference.asRelation (Recon.R31Difference.pull e y))
```

This is `Recon.R31Difference.not_sameHypLE_three_of_card_pair` with its
implicit inputs made explicit. Its intended use is to screen the application
of the interval clause as a way to furnish `Extends e x y` in
`Recon.R30LatinDescent.ExtensionAtMinNonIso C`; it gives **no** such extension.
The failure holds for every distinct pair, hence also for the `GlobalMinAll`
pair. Neither minimization, `C` (including no integral H1), nor a coherence
assumption enters. The two-point collapse and singleton difference classes
use undirectedness (and looplessness for the graph diagonal), but no finiteness.
The two-frame obstruction uses finiteness and `3 ≤ n` in degree recognition.
This does not transfer to directed decks where reversing a pair can change
its bits without changing its two-point isotype.

**Inputs and reproduction.** The only explicit import is the pointed-pair-
symmetric `Recon.Checked.L_…__pointed_pair_symmetric`, verified on
`origin/main` at `75a371a`; its `extE`, `extE_a`, `extE_adj`, `isoOn`, `deg_extE`,
and `deg_T0` are used. No round-30 Scratch import. Relevant Mathlib files under
`Mathlib/`: `Logic/Relation.lean` (`ReflTransGen`, `reflTransGen_iff_eq`);
`Combinatorics/SimpleGraph/Basic.lean` (`adj_comm`), `Maps.lean` (`comap`,
`Iso.comap`), and `Finite.lean` (`Iso.degree_eq`, `ncard_neighborSet`).

- Scratch: `lean/Recon/Scratch/<frozen no_h1 step>/r31_difference.lean`.
- Exact source archive: [difference/source.lean.txt](difference/source.lean.txt).
- Exact path/command (`cd lean && lake env lean Recon/Scratch/…/r31_difference.lean`),
  matching hashes, Lean 4.36.0, exit **0**, and six axiom queries in
  [difference/compile.log](difference/compile.log).
- **Statement elaboration:** `DifferenceClassIntervals` (not a theorem here).
  **Complete local theorems:** same-labelled two-point equivalence, singleton
  class identity, survivor-map translation, discrepancy inclusion, and
  the ≤2/≤3 premise obstructions. **No gate submission or checked increment.**

Stopped early on the concrete comparison-premise failure. No desk mutation,
gate action, or graph search.

## Parent integration of independent review

The independent triager reproduced the unchanged Lean source and the scope
claim. The parent corrected the Dammak et al. section reference above to
§2.1 and clarified that unconditional reversal-path connectivity extends
the paper's premise-dependent definition. No Lean source or compiler evidence
was changed. See [triage.md](triage.md).
