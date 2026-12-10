---
name: recon-fleet
description: Run the reconstruction proof fleet with Freehand, Astra and Sol; coordinate leases, bounded workers, independent reviews and Lean-gate submissions.
---

# Reconstruction fleet with Freehand

Read `AGENTS.md` and `CLAUDE.md` first. The latter remains the shared operating
manual; adapt only its harness/model instructions. See `docs/freehand.md` for
setup. Skills are instructions, not automatic workflows or approval to spend.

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
- Give every worker a step, exact input files, distinct output paths, a time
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
4. Execute the requested bounded recipe below, inspecting each report before
   scheduling its dependent stage. Do not execute `.claude/workflows/*.js`:
   those scripts depend on the Claude workflow runtime.
5. Record sketches, dead ends and lease releases through the desk CLI. Builders
   iterate with `gate.py precheck`, then submit with `gate.py check` only when
   authorized. Nothing edits the ledger by hand.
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
| `think` | Two Astra thinkers at maximum effort on different angles by default, then a separate Sol red-team review of **every** sketch, including partial claims from a stuck worker. |
| `build` | One Sol builder first; at most two additional builders only after inspecting the first failure and explicitly choosing escalation. Distinct drafts. Gate decides. |
| `redteam` | Sol attacks candidate lemmas, not the main conjecture at small n; a builder may formalize a negated twin. |
| `reduce` | Design 2–4 genuinely smaller children, draft the implication, dry-run the reduction gate, review independently, then submit. No silent statement changes. |
| `campaign` | One step by default, at most about 12 workers; main session selects think/build/redteam/reduce based on evidence, then reports and releases. |
| `deepthink` | Requires a user-approved budget; details below. |

## Deep campaign checkpoint

Do not infer a deep campaign budget from a request to inspect setup or pick a step.
Ask for a cap on lines, sittings and time if one has not been supplied.

- **Ideas phase:** up to six Sol ideators through different lenses and one
  independent Sol triager. Return a ranked list; the user picks lines before
  the next invocation.
- **Deep phase:** each selected line gets an Astra sitting at maximum effort, then
  an independent Sol referee. Default at most two sitting/referee pairs per line
  within the approved budget. Thinker appends to the notebook; only the referee edits the
  paper-review summary sections. These sections do not make a claim checked.
- Pass goal, context files, notebook path, holder and the existing dry count in
  each assignment. Persist useful partial work early. Do not repeat dead ends.
- Preserve the deepthink paper-only constraint: no enumeration, random graph
  sampling, class-size tables or no-witness counts. At most one explicit
  hand-constructed graph/family for testing a candidate lemma, with a written
  verification. This is not a small-n attack on the main conjecture.
- Stop on a candidate argument for the goal, a candidate counterexample, or two
  consecutive sittings without a new claim surviving paper review. Inspect it
  in the main session; it is still a sketch until formalized and through the gate.
- Never ask an agent to keep going indefinitely. A paused or blocked line is an
  acceptable outcome. Report remaining gaps precisely.
