# Round 38 brief: the marked-deck statement (MDS)

Paper research round, chosen by the user on 2026-12-23 after round 37. The Lean-first rule
is suspended for this round, as in rounds 35b–37: paper mathematics is the work, and every
argument stays a sketch until formalised and gated. No graph enumeration or sampling;
explicit hand-built graphs are welcome.

## The statement

J is a finite graph, Γ = Aut(J), C ⊆ V(J), Ω = Γ·C, A, B ∈ Ω, A ≠ C. A marked card at z is
(J − z; {A − z, C − z}), an unordered pair of vertex subsets; marked cards are isomorphic
if a graph isomorphism carries the unordered pair to the unordered pair.

> **MDS.** If there is a bijection π of V(J) and, for every z, an isomorphism
> J − z → J − πz carrying {A − z, C − z} to {B − πz, C − πz}, then some γ ∈ Γ maps
> {A, C} to {B, C}.

Writing A = aC, B = bC with S = Stab_Γ(C), the conclusion says b ∈ SaS ∪ Sa⁻¹S: the two
symmetrised orbitals of Γ on Ω containing (C, A) and (C, B) coincide.

## Why it matters

- r35 Claim 7: under the degree gap at a repeated non-twin pair (x, y) with J = G − x − y,
  G is reconstructible iff MDS holds for (J, C, A) and all B. This is R2.
- r37 Theorem R (profile_marking): R1 pairs satisfying the deck-checkable marking (W1),
  (W2) reduce to the same statement. So MDS sits under R2 and the marked part of R1.
- Already covered on paper: J card-rigid at some z (r35 Theorem 8′ / Claim 8: one marked
  card map that extends to J suffices); J with an h.e. set (r35 Cor 13a); J or Jᶜ
  disconnected (r36 Cor 11, 11a, 11b). What remains: **J and Jᶜ connected, J card-rigid
  nowhere (r35 N5), no h.e. set.**
- Honest limit (r36 construction line, Lean draft r36_cs_of_rc): by false-twin padding,
  statements of this kind follow from the reconstruction conjecture, and a counterexample
  to MDS with the gap yields a non-reconstructible graph. So MDS is no easier than
  reconstruction for these graphs; the value is that it is a structured, group-theoretic
  form of exactly the remaining case.

## Read first (step tree `notes/sketches/<leaf>/`)

- `r35_research/double_coset/notebook.md` (Claims 1–8, Theorem 8′, N1–N5, Part II) and
  its referee reports; `r36_chirality/relevance/notebook.md` Lemma 1, Cor 8a;
  `r36_chirality/odd_order/referee.md` (R2 definition); `r37_nogap/profile_marking/`
  Theorem R and its referee report.
- `notes/literature/r35_repeated_card_sources.md` (Kocay 1984b, pseudo-similarity, Lauri).

## Closed routes (do not reopen)

Small-n enumeration; certificates forcing A_H = A_G after alignment; vertexwise ties beyond
walks, degrees and closed walks; bookkeeping splits of the leaf; the chirality statement as
a shortcut; induction on open-orbit depth that needs a second graph of smaller depth.

## Sanity tests

Name the step that uses symmetric 0/1 adjacency of J. Say where the argument fails for
Stockmeyer's tournaments and Kocay's 3-uniform hypergraphs, and for vertex-transitive J
where Ω and its orbitals are large.

## Deliverable

`r38_marked/<line>/notebook.md`: what you read (exact citations, full text or not),
definitions, numbered claims with full proofs, the outcome (a proof under stated
hypotheses, an explicit obstruction, or the precise stopping point with the missing
statement), and the continuation.
