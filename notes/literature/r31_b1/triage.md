# Round 31 B1 — independent triage

Started 2026-12-15 13:05:15 UTC. The read-only lease check saw the parent's live
holder `debe/r31-b1-bridges`. **Decision: stop both direct transfers. Zero
new exact B1 obligations to rank; no deep sitting justified by these sources.**
The two probes are complete local premise tests, not extensions or reductions.

## Ille–Kocay: what transfers, and what does not

I read the decisive passages of Ille–Kocay, *Graph Reconstruction by
Permutations*, *Ars Combinatoria* 86 (2008), 321–343 ([publisher scan](https://combinatorialpress.com/article/ars/Volume%20086/volume-86-paper-29.pdf))
in the local primary-source OCR: definitions and Lemma 1.2 (pp. 321–323),
Lemma 1.8/Cor. 1.9 (p. 324), §2 setup and Lemmas 2.1–2.2 (pp. 325–326),
Theorem 2.7 and the fixed-hole discussion/Fig. 6 (pp. 330–331), Lemmas
3.1–3.3 (pp. 331–332), Theorem 3.10 (p. 336), and the §4 cases and §5
conclusion (pp. 337–343). The cited Kocay 1988 paper itself remains UNVERIFIED.

- The paper pushes edges forward and writes products **left to right**.
  Write `p_t = extE (e t)`, relabel the target as `H.comap σ`, and set
  `q_t = p_t.trans σ.symm`, so `q_t t = t`. The paper's
  `r = q_x q_y⁻¹` then acts on source labels by
  `r a = p_y.symm (p_x a)`, not the inverse. The source `Dfin` is exactly
  its moved set. The permutation on original target labels is
  `ρ := p_y.symm.trans p_x`: for `p = p_x` **and** for `p = p_y`,
  `ρ (p a) = p (r a)`. In particular `x,y` are fixed respectively iff
  `u = σ x,v = σ y` are fixed respectively by `ρ`, and `ρ v = p_x y ≠ u`.
  Conjugating by `p_x` sends the second hole to `ρ v`, in the cycle of `v`;
  it does not in general send it to `v` itself.
- `G^r` is `G.comap r.symm`. Pulling `G^r = G^(r⁻¹)` back by `r` gives
  `G.comap (r.trans r) = G`: the **square** acts as an automorphism of
  **G**. On target labels put `A := G.comap p_x.symm`; the condition is
  `A.comap (ρ.trans ρ) = A`, not an automorphism of `H` and not in general
  `ρ² = 1`. Also `A.comap ρ = G.comap p_y.symm`. The partial composite
  is undefined at `x` and `q_x⁻¹ y = r⁻¹ y`; its inverse is undefined at
  `y` and `q_y⁻¹ x = r x`. A discrepancy of `G` and `G^r` must meet the
  latter set, since its bit at an inverse-surviving pair would be unchanged.
  Under the square premise equality with `G^(r⁻¹)` also gives the former
  bound. This constrains discrepancy edges, not other rows of the deck.
- The unequal hole-cycle branch of Theorem 2.7 needs the square premise
  and type 2; it covers one fixed and one moved hole under that premise.
  The both-fixed discussion on pp. 330–331 only gets a common
  two-deletion and alternate attachments, and leaves the general case
  unsettled even when `r² = 1`. The old **local**
  `targetRel_support_ge_three` eliminates one *relative* transposition
  with no square or minimality premise; it covers support two with both
  holes fixed, but not a product of several swaps. The distinction
  between two changed edges and two moved vertices matters. An odd-order
  `r` satisfying the square premise is already an automorphism of `G`
  (it is a power of its square), so §2 under that premise is not an
  exclusion of support three *without* the premise.
- In §§3–4 the assumption is `G' = G^(q_x q_y⁻¹) = G^(q_x q_z⁻¹)` for
  distinct `x,y,z`; Lemma 3.1 puts `q_y q_z⁻¹` in `Aut(G')`, **not**
  `Aut(G)`. With the two relative pushforwards written as
  `A.comap p_y` and `A.comap p_z`, equivalence to the target-side statement
  is by pulling both back along `p_z.symm`: `A.comap (p_z.symm.trans p_y) = A`.
  Again the automorphism is of the first **lift** `A`, not of `H`.
  Lemmas 3.2–3.3 exploit a *single* discrepancy set `G △ G'` that can be
  transported by both partial maps. Theorem 3.10 adds the four-distinct
  condition on `y,z,q_y⁻¹ x,q_z⁻¹ x`; it concludes equality of the
  aligned target with one of the three pushed copies. §4 still assumes
  the shared-left equality: the equal-preimage/type-2 branch (4.9,
  p. 341) closes with `G^{q_y} = H` in paper labels; the corresponding
  type-1 branch (4.10, pp. 341–342) allows a two-edge near-miss. §5
  suggests other equalities rather than deriving one from the full deck.

**Actual barrier type.** `no_sharedLeft_of_distinctCards` uses `n ≥ 3`,
`A,B : SimpleGraph (Fin n)`, `Hypomorphic A B`, `¬Nonempty (A ≃g B)`,
`∀ i j, Nonempty (card A i ≃g card A j) → i = j`, and three actual
card maps at source/target labels `(i,a),(j,b),(k,c)`. It requires only
`j ≠ k`: `i` need not differ from either, and no separate target-label
inequalities or common `σ` are required. The checked `deg_T0` compares the
holes of *any* given card isomorphism using the deck's whole edge count;
it does not require that isomorphism to be a row of a chosen alignment.
Card distinctness is only on the source. It makes every automorphism of
`A` the identity, since the automorphism restricts to an isomorphism
between the cards at a vertex and its image. Thus the shared-left equality
forces the two right filled maps to be equal, independently of rigidity
of the individual cards. Then `iso_of_equalRows` uses the two survivor
restrictions and the matched full degree at `k` to settle the only
remaining unordered pair `{j,k}`. This contradicts nonisomorphism. No
converse from asymmetry to card distinctness is needed. Rigidity is a
**separate** assumption in the scout's discussion of uniqueness of the
family: distinctness pins the alignment, and rigidity pins the individual
rows. It is not in this theorem, and neither property is assumed by B1.

**Single hand control (as supplied; no search).** Take `G=A` on `u,v,a,b,c,d`
with edges `{ua,uc,va,vd}`, let `ρ=(a b)(c d)`, and take
`H={ub,ud,va,vd}`. The filled map `id` at `u` and `ρ` at `v` fix their
holes and give the required restrictions: off `u` both `A` and `H` have
`va,vd`; off `v`, `A.comap ρ` and `H` both have `ub,ud`.
`A.comap ρ={ub,ud,vb,vc}`, so neither lifted graph equals `H`.
At `a,b` the degrees change `(2,0) → (1,1)` (square sum −2), at `c,d`
`(1,1) → (0,2)` (+2), and the hole degrees stay `(2,2)`. Thus equality
of the full sum (both 14) cannot be attributed separately to each swap.
The map `(a d)(b c)` fixes `u,v` and sends the four edges of `A` to
`ud,ub,vd,va`; it supplies the alignment (and maps at the other holes).
This is an isomorphic pair and this support-four pair of rows is not a
`GlobalMinAll` pair: rows from the whole-graph isomorphism have support
zero. It controls only the proposed per-swap inference, not B1 itself.

## Hagendorf–López–Rauzy: the input is same-subset hypomorphy

I read Hagendorf–López–Rauzy, *Caractérisation des classes de (≤ 3)-hypomorphie
à l’aide d’interdits*, *Proyecciones* 32(2) (2013), 91–105
([DOI](https://doi.org/10.4067/S0716-09172013000200001)), §1 pp. 92–93,
the tricolour discussion pp. 94–95 and reference [1] p. 103 in local text.
The source uses reflexive two-valued relations on **one base**; the same
subset `F` of size **at most** `n` occurs on both sides. Isomorphisms may
permute `F` and need not be coherent across subsets. Under ≤2-hypomorphy
an unordered pair can differ only by reversing an oriented pair; a
reversal path can traverse such a pair in either direction. On p. 93 the
unnumbered interval sentence invokes [1], López (1978), pp. 303–317: under
≤3-hypomorphy the reversal classes are intervals. This applies to both
relations by symmetry. It has no finite-base requirement in that clause.
López's original text and argument remain UNVERIFIED; the 2013 binary
relation statement is the one used, not a multiposet specialization.
`DifferenceClassIntervals` accurately elaborates that clause using finite
subsets, symmetric `RevStep` under reversal and `ReflTransGen`; there is
no theorem inhabiting that Prop in the artifact, and no barrier assumes it.

- In the graph encoding `asRelation G a b := a = b ∨ G.Adj a b`, a
  permutation of `{a,b}` cannot alter the undirected off-diagonal bit.
  The diagonal is automatic, so `SameHypLE 2` gives labelled equality,
  even on an infinite base. `SameHypLE 3` contains this case via `.mono`
  (`2 ≤ 3`); this is not an argument about exactly-three subsets. Comparing
  `G` with `H.comap p` in any fixed relabelling therefore cannot furnish the
  premise under nonisomorphism.
- For two actual pullbacks `K_t := H.comap p_t` on **source** labels, a map
  at hole `t` compares survivor `S` with the image `p_t '' S`, not
  `σ '' S` or `p_s '' S` in general. The pullbacks agree with `G` away
  from their respective holes, and are always isomorphic to each other
  without labels. `SameHypLE 2` would make them equal. At distinct holes
  they would then agree with `G` except possibly on `{x,y}`; `K_x` has
  the same degree at `y` as `K_y`, hence as `H` at `σ y`, hence as `G`
  at `y` by `deg_T0`. This fixes that bit and yields `G ≃g H`. The full
  family indexed by the permutation in the barrier type furnishes
  `Hypomorphic G H`; no independent extra deck, tagging, rigidity, or
  minimization premise is smuggled in. The pair restriction is necessary
  for the two-hole argument: a single row is not a global isomorphism.
- Reversal classes, `Dfin`, and adjacency symmetric difference are three
  different things. Reversal has **no edges** for symmetric relations;
  the unconditional `RevStep` connectivity in the probe is singleton
  even for unequal graphs. Strictly, the paper introduces its difference
  classes *under* ≤2-hypomorphy; for unequal symmetric graphs that premise
  fails, so the singleton remark outside it is about the probe's extension
  of the definition, not an application of the interval clause. `Dfin`
  records different **images** of individual vertices. An edge of
  `K_x △ K_y` must meet `{x,y}` and also meet `Dfin` (possibly at the same
  endpoint), but neither condition makes its component a reversal class
  or an interval. Citation correction: in Dammak–López–Pouzet–Si Kaddour
  [arXiv:math/0601118v1](https://arxiv.org/abs/math/0601118) the Boolean-sum
  passage is PDF p. 4, **§2.1**, not §2.2; the same-labelled-subset
  condition is defined on PDF p. 2. It is a different use of differences.

This rules out the direct comparison, and the same two-point obstruction
applies to an encoding that recovers the original edge bit from the pair
isotype on those labels. It does not rule out different encodings, different
permutation identities, or structural methods generally. A new encoding
would still need both a derivation of the relevant same-subset comparisons
and an inference to a card map in the original `H` with the required images.

## Local verification and remaining obligation

Both scout files have a single explicit import, the mainline checked
`Recon.Checked.L_…__pointed_pair_symmetric`, verified against `origin/main`
`75a371a`. Its `extE`, `extE_a`, `extE_adj`, `isoOn`, `deg_extE`, `deg_T0`
are generic helpers; the proofs do not use that module's class theorem.
Neither file imports a Scratch module or the frozen `no_h1` leaf, assumes
the target/conjecture, or calls a literature assertion. The translation and
barrier theorems have bodies, with no open proof goals. The nonisomorphism
premises describe hypothetical pairs; the statements do not assert such a
pair exists, nor derive a result by assuming there are none. **Residual
hypotheses used: none** (in particular neither diameter two nor the integral
H1 exclusion). That exclusion is about an involutive automorphism of `G`
acting by `-1` on a specific integral kernel; a relative permutation whose
square acts as a graph automorphism does not supply it. The barriers use
simple undirected adjacency (including the unique unordered last pair),
and the finite-degree arguments use `3 ≤ n`. Distinct holes are impossible
at orders 0 and 1; order 2 is not covered by the degree argument (the
existing `Basic.lean` reconstruction anchor illustrates why). Undirected
two-point equality cannot be applied to opposite directed orientations.
Disconnected graphs and isolated vertices require no extra restriction for
the typed barriers.

[Reproduction log](triage/reproduce.log): from `lean/`, the two unmodified
Scratch files `Recon/Scratch/<frozen-leaf>/r31_ille.lean` and
`Recon/Scratch/<frozen-leaf>/r31_difference.lean` each compiled using
`lake env lean` (Lean 4.36.0, exits **0**, byte-identical to their archived
sources). Read-only stdin reruns with [Ille queries](triage/ille_axioms.lean.txt)
and [difference queries](triage/difference_axioms.lean.txt) each exited **0**;
queried barrier and translation theorems use only `propext`,
`Classical.choice`, `Quot.sound` or a subset. See the log for exact paths,
commands, full SHA-256 values, and elaborated key types. The old support and
Latin files are the parent's local [baseline reproduction](baseline/README.md),
not additional imports or checked dependencies.

For the actual frozen leaf `Recon.ClassReconstructible C` (the stated
`walk_degenerate__no_h1` predicate on **G**, not on `H`), the remaining
local B1 formulation is `Recon.R30LatinDescent.ExtensionAtMinNonIso C`.
At `n ≥ 3`, under `C n G` and hypothetical nonisomorphism, take actual rows
`e t : card G t ≃g card H (σ t)` and a distinct pair `x,y` minimizing
support across **all** alignments, **all** actual families, and **all**
distinct pairs. The missing step is to furnish, for **every** `z ∈ Dfin e x y`,
an actual `f : card G z ≃g card H (σ z)` satisfying
`∀ a, a ∉ Dfin e x y → extE f a = extE (e x) a`. This preserves the given
target hole and the actual exterior images. `GlobalMin` is the weaker
comparison over all families and all distinct pairs at the fixed `σ`, not
merely the current rows. The local `globalMin_extends_iso` consumes that
weaker minimum plus `Extends` via `extends_coherent` and `coherent_min_iso`;
`extensionAtMinNonIso_iff` makes the B1 formulation equivalent to the class
statement, not a smaller reduction. Neither source forces the required
maps or a separate closing premise there. A larger support lower bound,
formalization of an unavailable premise's conditional conclusion, or a
rename of this exact B1 formula is not a next target.

Stopped on the two concrete premise obstructions, not for lack of compiler
API or time. No graph enumeration, random sampling, extra hand control,
gate action, or checked increment.

End of triage: 2026-12-15 13:10:15 UTC. Final read-only lease query still showed the parent holder.
