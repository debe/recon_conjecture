# Lean-first research contract

This is the default research method for **both Claude Code and Freehand**.
Read `CLAUDE.md` for the soundness rules, lifecycle, leases and human checkpoints.
Those rules are unchanged. Model choice, paper review and local compilation do
not make a statement checked.

## Work on the next useful formal obligation

Start from a frozen statement, a checked dependency, or an explicitly proposed
bridge needed by an open target. State the intended downstream use; an easy but
unrelated lemma is not a substitute for the requested work. A suggested use is
not a kernel-checked reduction.

1. Read the actual Lean statement and the exact declarations available in the
   checked library and Mathlib. Check ledger status on main before treating a
   repository theorem as a checked dependency. Gate-accepted dependencies in
   the same PR may be composed where the gate permits, but must be listed as
   pending submissions, not checked imports.
2. Write the next statement in Lean **before** extending its paper argument.
   Use a draft under `lean/Recon/Scratch/<step>/<label>.lean`. A definition of a
   candidate Prop can test elaboration; it is not a theorem about that Prop.
3. Try a direct build first. A surviving paper sketch is **not** a prerequisite.
   Reuse existing declarations, prove small helpers, and compile after each
   meaningful change. Keep the hypotheses and target fixed.
4. If blocked, record the exact remaining Lean goal or fully quantified missing
   lemma, relevant imports, last compiler output and the attempted draft path.
   Separate a mathematical gap from a missing API or elaboration problem.
5. Use one bounded thinking pass to address that obligation, not to grow a chain
   of unchecked intermediate claims. Hand a usable formal artifact to a builder
   immediately. Do not advance to the next mathematical claim while the current
   one still rests on an unformalized essential lemma.
6. For a frozen target, iterate `gate.py precheck`, then submit with `gate.py check`.
   For a proposed root, use the compiler only: **even precheck requires frozen**.
   Obtain two independent fidelity reviews and human approval before freezing.
   Never change the gate or bypass a status check to count a draft as accepted.
7. Ship through CI. Only a green, merged record on main is **checked**. A local
   gate ACCEPTED is a submission. A local compiler success is a development
   artifact. A paper argument remains a **sketch**, including a referee's agreement.

## External Lean library: grh-lean (read-only reference)

A local clone of `lsernau/grh-lean` (commit 72fead1, Lean v4.35.0, Mathlib 56a00585) is at
`/home/db/repositories/grh-lean`: `grh-compact/src/{Lib,New}` and the readable edition
`grh/src`, with `grh/GUIDE.md`, `grh/CONTENTS.md` and `grh/INDEX.md` as maps. Grep it for
finite algebra, group, determinant or counting lemmas when an obligation needs one. Our
survey of what is there and what does not transfer to ML is in
`notes/literature/grh_compact/README.md`. Read only: never build it, run its scripts, or
import it. Its GRH claim is UNVERIFIED. **Copying is allowed:** take a lemma's statement
and proof into your Scratch or proof file, adapted to our pin (Lean v4.36.0) and gate
rules (no `attribute`, global `instance`, `structure`, `class`, `notation`, `seal`, double
quotes; helpers inside the file's namespace). Keep a short attribution comment on each
copied block: source file:line, grh-lean 72fead1, Apache-2.0, Copyright 2026 Anthropic PBC.
The gate re-verifies everything, so a copied lemma counts only once our build accepts it.

## Bounded thinking, not paper-first campaigns

A thinker works against an exact formal obligation, using Lean and compiler
feedback. Its concise handoff contains:

- the target and its intended consumer;
- an exact Lean statement with all hypotheses and binders;
- checked/Mathlib declarations actually used, with imports;
- a draft path and reproducible compile command/output;
- whether only the statement elaborates or an entire proof compiles;
- the one next blocking obligation, or the gate-ready candidate.

Mathematical explanation is welcome, but cannot substitute for these artifacts.
Do not treat an old notebook's "verified lemmas" as checked imports. Do not use
placeholders, extra assumptions, or a theorem asserting P from a hypothesis P
to disguise an unresolved proof as a completed one.

Default to one builder. Escalation needs an explicitly chosen different formal
approach after reading the failure. A compiler attempt should stop after its
assigned time/iteration budget, rather than retrying indefinitely. Deep work
requires a user-approved budget, an exact obligation and formal checkpoints;
it stops at a useful handoff, a concrete flaw, or its budget. Paper survival
never resets a formal-work stopping counter. Pure paper exploration is an
explicitly requested exception, not the campaign default.

## Reduction and relevance

If a target is too large, use `check-reduction` to connect 2–4 genuinely smaller
children to it. Do not manufacture a split with a disguised copy of the parent,
a circular dependency, or an unproved assertion that a helper suffices. A useful
standalone bridge can instead be proposed as a root, with the usual reviews and
human approval. Do not inflate the ledger with every tactic-level helper;
helpers can live inside a submitted proof's permitted namespace.

A small-graph test may attack a candidate lemma or its encoding; it does not
replace a general proof. Do not search small n for the main conjecture.
Literature facts remain cited or UNVERIFIED, not implicit assumptions in Lean.

## Review and reporting

Reviewers check statement fidelity, circularity, vacuity, unintended hypotheses,
actual imports and compiler/gate output. They reproduce the relevant compilation
when practical. A flaw or a computational witness is not a **refuted** ledger
step: that word requires the negated twin to be checked on main.

A round ends with one of:
- a submission awaiting CI, or a checked increment after merge;
- a submitted/recorded kernel-checked reduction (distinguish local from main);
- a precise formal blocker and the draft/compiler evidence;
- a proposed statement awaiting its reviews/human approval.

Report sketches separately and do not count notebook length, idea counts,
reviewer agreement or locally compiled helpers as checked results. State which
formal dependency was removed, or exactly which one remains. Do not claim
progress on the reconstruction conjecture itself while its root is unchecked.
