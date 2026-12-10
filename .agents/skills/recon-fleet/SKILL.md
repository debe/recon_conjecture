---
name: recon-fleet
description: Run the reconstruction proof fleet with Freehand, Astra and Sol; coordinate leases, bounded workers, independent reviews and Lean-gate submissions.
---

# Reconstruction fleet with Freehand

Read `AGENTS.md` and `CLAUDE.md` first. The latter remains the shared operating
manual; adapt only its harness/model instructions. See `docs/freehand.md` for
setup. Read `docs/lean-first.md` for the shared research contract. Skills are
instructions, not automatic workflows or approval to spend.

## Roles and launch contract

- `.freehand/agents` links to the shared `.claude/agents/` role definitions.
- Mirror the Claude recipes: **Fable → Astra**, **Opus/supporting roles → Sol**.
  `.freehand/fleet.json` assigns Astra at maximum effort to thinkers, and Sol to
  strategist, builder, red-team, fidelity-reviewer and librarian.
- Short ideation uses `thinker --model sol --effort high`; deep sittings retain
  the default **Astra with `--effort max`**. Do not downgrade deep mathematical
  work to Sol. Refereeing is a separate Sol session, not the thinker's self-review.
- `python3 tools/freehand/fleet.py run <role> --label <label> --task-file <file>`
  prints a preview. `--execute` starts one worker. This is a separate Freehand
  process, not Claude Code, and not a native Freehand subagent API.
- Give every worker an exact Lean obligation, checked dependencies, intended
  downstream use, input files, distinct output paths, a time
  budget, the parent's lease holder, and a stopping condition. Example:

  ```sh
  python3 tools/freehand/fleet.py run thinker --label t1 \
    --task-file /tmp/recon-t1.md --timeout 1800 --execute
  ```

  If the parent shell tool has a shorter deadline, start the **launcher** with
  `nohup`, save its PID/output log, and poll it; do not let the parent tool kill
  the launcher while it owns a worker. Workers themselves still must not detach
  jobs. Read the report path printed at completion. Local requests, event logs and
  reports live in ignored `.freehand/runs/`. Research artifacts belong in
  `notes/` or `lean/Recon/Scratch/`, not just in these disposable logs.
- A worker's successful exit is not mathematical acceptance. Confirm all gate
  claims with `desk.py status`; only CI-green, merged results are checked.
- Launch no worker from inside another worker. Parallel workers must have
  disjoint output paths. The parent owns borg, the lease, git and shipping.
  Workers may heartbeat the supplied holder, but must stop on lease loss.
- The timeout interrupts Freehand gracefully before escalating to a process-group
  kill; it is not a money cap or guaranteed cleanup of every descendant. Workers
  must not detach jobs. On timeout, inspect
  partial files and running processes before retrying; do not assume completion.

## Main-session sequence

1. Inspect the working tree. Follow `CLAUDE.md` §9 on a clean research branch;
   don't overwrite somebody else's work. Run the desk summary, read recent
   rounds and the selected step's dead ends, and read the borg inbox.
2. Announce the selected step and angle through borg, then acquire its lease.
   If another fleet holds it, ask instead of racing it. Report missing borg.
3. Run `python3 tools/freehand/fleet.py doctor`. If it reports missing trust or
   protection hooks, stop and ask the human; never edit those settings yourself.
4. Default to one direct builder, even without a paper sketch. Think only on an
   exact formal blocker; require a compiled statement/proof probe and compiler
   output. Execute the requested bounded recipe below, inspecting each report before
   scheduling its dependent stage. Do not execute `.claude/workflows/*.js`:
   those scripts depend on the Claude workflow runtime.
5. Record sketches, dead ends and lease releases through the desk CLI. Builders
   iterate with `gate.py precheck`, then submit with `gate.py check` only when
   authorized and the target is frozen. Proposed roots compile locally only;
   even gate precheck requires freezing after independent reviews/human approval.
   Nothing edits the ledger by hand.
6. Read all artifacts, confirm status, write a round report and follow the normal
   audit/PR shipping process. Keep local runs, credentials and unrelated
   untracked files out of the commit. If nothing closes, change direction rather
   than repeat the same attack with more agents.

## Recipe equivalents

The existing JS workflows remain useful references for their prompts and bounds,
not executable integrations. These are manually orchestrated Freehand equivalents:

| Request | Sequence and limits |
|---|---|
| `librarian` | Up to three Sol scouts for literature, Mathlib and synthesis; cite or mark UNVERIFIED; propose only. |
| `fidelity` | Two separate Sol reviewers: back-translation and testing. Neither may be the author. Human approval remains mandatory. |
| `think` | One bounded Astra pass on an exact formal obligation; at most two angles if requested. Require a Lean probe and compiler evidence, then independent Sol artifact review. |
| `build` | Default entry point: one Sol builder from the exact statement and checked declarations, no sketch prerequisite. Additional builders only after explicit escalation. Distinct drafts; gate decides. |
| `redteam` | Sol attacks candidate lemmas, not the main conjecture at small n; a builder may formalize a negated twin. |
| `reduce` | Design 2–4 genuinely smaller children, draft the implication, dry-run the reduction gate, review independently, then submit. No silent statement changes. |
| `campaign` | One useful formal obligation by default: build → at most one bounded think/retry on an exact blocker → genuine reduction or precise handoff. No automatic speculative fan-out. |
| `deepthink` | Requires a user-approved budget; details below. |

## Deep campaign checkpoint

Do not infer a deep campaign budget from a request to inspect setup or pick a step.
Ask for a cap on lines, sittings and time if one has not been supplied.

- **Ideas phase:** default two Sol scouts and one independent Sol triager. Each
  candidate gives an exact first Lean statement, checked/Mathlib dependencies,
  intended consumer and an API/statement probe. Rank useful near-term formal
  targets, not a long speculative menu. The user picks before the next invocation.
- **Deep phase:** each selected typed obligation gets an Astra/max Lean sitting,
  then a separate Sol reviewer who inspects the actual type/imports and reproduces
  compilation. Default one sitting/review pair; at most two within the approved
  budget. Use explicit launcher timeouts for Freehand workers.
- Pass the exact statement, dependencies, context, distinct Scratch paths, holder
  and time budget. Write concise formal handoffs, not ever-growing notebooks.
  Legacy paper-review summaries are sketches, not checked dependencies.
- No graph enumeration, random graph sampling or no-witness tables during deep
  work. One explicit hand control may test a lemma. This does not forbid Lean
  finite combinatorics or compiler tests.
- Stop at the first useful formal handoff, a concrete flaw, two failed formal
  attempts, or the budget. Paper survival does not reset a stopping counter.
  Next is a builder or proposed-root reviews/human approval, not more paper claims.
- Report statement elaboration, complete local proof compilation, gate submission
  and CI-green/merged checked status separately. No open-ended "keep going" sitting.
