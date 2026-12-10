# kelly_hom_count: formal development handoff

**Status: proposed; not checked.** The complete local Lean draft compiles and an
independent import of its exact statement typechecks. Its local axiom report lists
only `propext`, `Classical.choice`, and `Quot.sound`. These are compiler diagnostics,
not a gate verdict. No gate precheck/check was attempted: both require a frozen step.

## Exact target

The desk-generated statement is `Recon.Statements.S_kelly_hom_count`:

```lean
∀ n k : ℕ, ∀ G H : SimpleGraph (Fin n), ∀ F : SimpleGraph (Fin k),
  k < n → Recon.Hypomorphic G H →
  Nat.card (F →g G) = Nat.card (F →g H)
```

Maps are arbitrary graph homomorphisms, not embeddings or induced embeddings.
Empty and disconnected patterns are included. The strict `k < n` is essential to
the proper-image argument; no separate `n ≥ 3` hypothesis is assumed.

## Actual dependencies and downstream use

The draft imports Mathlib and these two existing checked modules:

- `Recon.Checked.L_conj_kelly_ulam__disconnected__kelly_induced_count`:
  equality of counts of proper induced copies from hypomorphism.
- `Recon.Checked.L_conj_kelly_ulam__disconnected__iso_of_component_counts`:
  its generic `match_fibres` helper supplies a bijection of finite families with
  matching isomorphism-class counts. The component reconstruction conclusion is
  not needed for this proof.

The intended consumers are the proper-size hom-count premise of t4's Theorem K
and the endpoint-theta counting identities. Those downstream arguments are still
sketches; this handoff is not a reduction of ML or the reconstruction root.

## Compiled construction

All helpers are in the permitted `Recon.Checked.L_kelly_hom_count` namespace:

1. `copy_card` restricts the induced-copy counts to proper vertex subsets.
2. `matching` uses the two checked imports to match all proper induced subsets
   between the hypomorphs, with an isomorphism on each matched pair. The matching
   need not preserve inclusions; no global graph isomorphism is asserted.
3. `homImage`, `restrictHom`, and `fiberOntoEquiv` factor each homomorphism through
   its image as a surjective homomorphism. The image is proper because its size
   is at most k, and k < n.
4. `ontoCongr` transports these surjective maps across an induced-graph isomorphism.
5. `homDecomp`, `Equiv.sigmaCongr`, and `Nat.card_congr` compose the bijections and
   yield the exact target. No extra mathematical hypothesis or placeholder remains
   in the current draft.

The first compile exposed a missing finite-type instance through a definition;
using a reducible abbreviation fixed it. The final dependent-sum equivalence
needed an explicit type annotation. These were compiler obligations, not reasons
to extend a paper argument.

## Files and reproduction

- Working draft: `lean/Recon/Scratch/kelly_hom_count/b1.lean` (gitignored).
- Reproducible archive: `notes/sketches/kelly_hom_count/b1.patch`.
- SHA256 of the draft:
  `5af28df2c330bf47e811a3016e3ed604005272d76c4a2940bca4fc2464272699`.
- Local diagnostics: `notes/sketches/kelly_hom_count/compile.log`.

On another checkout, **if the draft does not already exist**, restore it with:

```sh
git apply notes/sketches/kelly_hom_count/b1.patch
cd lean
lake build Recon.Statements.S_kelly_hom_count
lake env lean Recon/Scratch/kelly_hom_count/b1.lean
```

Scratch is intentionally excluded from Lake's named library targets. For a local
independent-import/axiom diagnostic, emit its object file explicitly:

```sh
mkdir -p .lake/build/lib/lean/Recon/Scratch/kelly_hom_count
lake env lean -o .lake/build/lib/lean/Recon/Scratch/kelly_hom_count/b1.olean \
  Recon/Scratch/kelly_hom_count/b1.lean
```

Then use a separate Scratch diagnostic file importing the statement and
`Recon.Scratch.kelly_hom_count.b1`, with:

```lean
example : Recon.Statements.S_kelly_hom_count := Recon.Checked.L_kelly_hom_count
#print axioms Recon.Checked.L_kelly_hom_count
```

The archive was restored in an empty temporary checkout and compared byte for
byte with the compiled draft. The diagnostic file is not the gate candidate.

## Required next checkpoint

Two independent fidelity reviews and human approval are still missing. No review
verdicts have been fabricated or recorded by the statement's author. Freehand's
worker launcher currently reports the human-installed protection hook missing,
so Sol reviewers have not been launched. See `docs/freehand.md` for activation.

The root remains proposed. The desk does not lease proposed roots; coordination
intent was announced through borg, with no claim to a frozen-step lease. After
the required reviews and human approval, freeze it, acquire its lease, and use
precheck/check on the unchanged draft, followed by CI and merge. Do not start the
next theta lemma by treating this draft as an already-checked import.
