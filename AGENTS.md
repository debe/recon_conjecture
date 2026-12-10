# Reconstruction proof fleet — Freehand entry point

Read `CLAUDE.md` before doing research or changing project tooling. Despite its name,
it is the shared operating manual: its mathematical definitions, vocabulary, Lean
gate, leases, human checkpoints and shipping rules apply to **every** harness.
Freehand loads this file **instead of** the root `CLAUDE.md`, so explicitly read it.

## Research method

Read `docs/lean-first.md`. The default is **statement → build → bounded formal
thinking on a blocker → gate → CI**, not sketch → more sketches. Astra thinkers
work on exact Lean obligations and compile probes; Sol builders and reviewers
use those artifacts. Never treat notebook agreement as a checked dependency.

## Freehand-specific setup

- Use **Astra and Sol**, not Fable or Opus. The project defaults live in
  `.freehand/fleet.json`: Astra at maximum effort for thinkers; Sol for
  orchestration, building, scouting and independent review. This mirrors the
  Claude recipes' heavy-thinker versus supporting-role split. Do not silently substitute another model family.
- Read `.agents/skills/recon-fleet/SKILL.md` for orchestration and `docs/freehand.md`
  for setup. `python3 tools/freehand/fleet.py list` lists the six role mappings.
- Role bodies are available through `.freehand/agents`, a symlink to
  `.claude/agents/`, to avoid two diverging copies. The Freehand launcher strips their Claude-specific model/tool front matter and
  supplies the selected Astra/Sol model explicitly.
- Freehand has a shell, **not** Claude Code's `Workflow` or `Task` tools. The
  `.claude/workflows/*.js` files are reference recipes, not executable Freehand
  workflows. Use bounded CLI workers and read their reports between stages.
- Start no campaign without the user's request. Deep campaigns additionally need
  an explicit budget and user-selected lines. Default to one step. Workers must
  not spawn further workers, message borg, commit, push or ship.
- The main session owns coordination and shipping. Before research, read the desk,
  latest handoffs and borg inbox; announce intent and acquire the lease. If borg
  is unavailable, report it rather than claiming coordination happened.

## Soundness and safety

- Only a CI-green result merged to `main` is **checked**. Local gate acceptance is
  a submission; a sketch or another model's agreement is never a result.
- Write drafts under `lean/Recon/Scratch/`; write paper work under `notes/`.
  Never hand-edit `ledger/`, `lean/Recon/{Basic.lean,Statements/,Checked/}`, the
  Lake files, the judge/desk/audit/CI/live tools, `tools/hooks/`, `tools/tests/`,
  `.github/`, `.gitattributes` or `.claude/settings*.json`. Use the desk/gate CLIs
  where authorized. The full trusted-zone rules are in `CLAUDE.md` §7.
- Never approve statements, set PR labels or push to `main`. Those remain human
  decisions, irrespective of harness.
- Freehand does **not** load `.claude/settings.json`. The human must enable the
  `pre_bash` bridge described in `docs/freehand.md`. Do not change global hook or
  trust settings yourself, or bypass a missing/blocked hook. The bridge is an
  accident guard, not a sandbox; CI and branch protection remain the backstops.
- Keep credentials, local runs and sessions out of git. Do not change or stage
  pre-existing untracked files such as `.omp/` as part of Freehand setup.

## Commands

```sh
python3 tools/desk.py summary
python3 tools/freehand/fleet.py doctor       # offline readiness checks
python3 tools/freehand/fleet.py list
cd lean && lake env lean Recon/Scratch/<step>/<label>.lean
python3 -m pytest tools/freehand -q          # launcher/bridge tests, no model calls
python3 -m pytest tools/tests -q             # existing tests, includes Lean builds
```

Run the `cd lean` command in its own shell, or return to the repository root before
running other commands. Follow `CLAUDE.md` for the precheck → check → PR lifecycle.
