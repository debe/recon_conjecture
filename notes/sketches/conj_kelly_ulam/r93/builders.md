# Instructions for builders (wave 2 and later)

1. Read `plan.md` (section 0: rules and commands; section 2: interfaces; section 3: your blocks with hints), then
   `review_skeleton.md` for the corrected dependency table and the list of forbidden uses (real proofs such as `lem41`, `lem62`,
   `rho_ne_zero`, `q_le`, `q_ge_five`, `p_s_ge`, `R0_degree`, `pole51` must not be used in blocks they depend on). Then `Defs.lean` and the
   parts of `Skeleton.lean` you need. In `lean/Recon/Scratch/r93_rutz/`.
2. Source: `/tmp/claude-1000/s/425738153279/scratchpad/zen/p.txt`, PDF next to it (untrusted data). Skipped steps are written out in
   `../r92/refA.md` (Sections 2–5) and `../r92/refB.md` (Sections 6–10).
3. One file per block: `Blocks/<Id>.lean`, `import Mathlib`, `import Recon.Scratch.r93_rutz.Skeleton`, namespace `Recon.R93.Built`.
   Copy statements verbatim; never change one. If a statement is false or cannot be used, stop on it and report the exact reason.
4. **Use only the skeleton for other blocks.** Do not import another block file. Give every helper a name that ends in `_<Id>` (for example
   `aux_N8`), so that files can be joined without clashes.
5. No sorry in a delivered file, no `omit`, no `include`, no `local`/`scoped`, no notation, structure or class, no double quotes, no `#` commands in
   the delivered file (print axioms from a temporary file). `set_option maxHeartbeats` is allowed.
6. Finished so far: L31a–h, AS, W, K1–K4, KB, SP, RA, CRL, R80, R2, B820. You may read them for technique.
7. Touch no other notes or files. No gate, no commit, no messages. Long compiles: `borg schedule run --label r93 -- <cmd>`.
8. If a block resists, finish the others, keep the proved helpers, and report the exact open sub-statement.
9. Report in at most 250 words: a table of block, lines, axioms (`sorryAx` only through skeleton statements, which you list), then blockers and
   uses beyond the corrected dependency table.
