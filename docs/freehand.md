# Freehand with Astra and Sol

The shared research method is [Lean first](lean-first.md): exact obligations,
checked dependencies, compiled drafts, bounded blocker work, then gate and CI.

Freehand is an alternative to Claude Code, not a second mathematical authority.
The same desk, leases, Lean gate, human checkpoints and CI apply. The Claude Code
setup is unchanged. This integration targets Freehand **0.1.4**; its CLI, discovery
and hook formats were inspected locally. Recheck them when upgrading Freehand.

## Where everything lives

| Path | Purpose | Loaded by |
|---|---|---|
| `AGENTS.md` | Freehand entry instructions; directs the agent to the shared manual | Freehand, when the clone is trusted |
| `CLAUDE.md` | Shared project policy, definitions and operating loop | Claude Code automatically; Freehand agents read it explicitly |
| `.agents/skills/recon-fleet/SKILL.md` | Freehand orchestration recipes, budgets and role/model guidance | Freehand's native skill discovery |
| `.freehand/commands/*.md` | `/recon` and `/recon-deepthink` prompt shortcuts | Freehand's native slash-command discovery |
| `.freehand/agents` | Symlink to `../.claude/agents`; one copy of each role | **Our launcher**, not native Freehand role discovery |
| `.freehand/fleet.json` | Astra/Sol model versions, role mapping and effort | **Our launcher**, not Freehand's own settings loader |
| `tools/freehand/fleet.py` | Preview/run one bounded worker; offline setup checks | Python, no extra dependencies |
| `tools/freehand/guard.py` | Adapts `pre_bash` to the existing `tools/hooks/protect.py` | Freehand, **after the human installs the hook** |
| `.freehand/runs/` | Ignored local worker requests, events and reports | Our launcher |
| `~/.freehand/` | Personal credentials, config, model registry and session history | Freehand itself; never commit this directory |

`FREEHAND_HOME` overrides the last location. The pre-existing `.omp/` setup is
independent and is not changed by this integration.

Freehand chooses `AGENTS.md` **before** `CLAUDE.md` in each directory; it does not
concatenate both. It discovers `.agents/skills/` and `.freehand/commands/`, but does
not execute `.claude/workflows/*.js` or load `.claude/settings.json`. The JS files
remain recipe references. There is no native `Workflow`/`Task` API in this setup.

## One-time human setup

1. Install Freehand and sign in with a provider that offers Astra and Sol:

   ```sh
   uv tool install freehand-ai       # alternatively: pip install freehand-ai
   export PATH="$HOME/.local/bin:$PATH"
   freehand login
   freehand models
   ```

   Defaults are `gpt-6.2-astra` and `gpt-6.2-sol`. Adjust their versions in
   `.freehand/fleet.json` if your provider exposes different Astra/Sol versions;
   there is no silent fallback to Claude. The launcher inherits your provider
   configuration, or accepts `--provider openai-responses|openai-chat|copilot`.
   The model registry alone is not evidence that your account can invoke a model.

2. **Enable the accident guard yourself.** Generate this clone's hook entry:

   ```sh
   python3 tools/freehand/fleet.py hook-config
   ```

   Merge the printed `hooks.pre_bash` entry into **your**
   `~/.freehand/config.json` (or `$FREEHAND_HOME/config.json`), preserving existing
   hooks and other settings. Do not replace the entire config with this fragment.
   The generated command uses absolute, shell-quoted paths. Add an entry for each
   clone/worktree you use. Nothing in this repository installs the hook or changes
   your personal settings automatically.

3. From the repository root, open `freehand --model gpt-6.2-astra --effort high`
   and make the folder-trust decision. This loads `AGENTS.md`, the skill and the
   project slash commands. Restart an old session if it predates the new files;
   initial project instructions are not retroactively replaced.

4. Check the local setup:

   ```sh
   python3 tools/freehand/fleet.py doctor
   freehand skills
   python3 tools/freehand/fleet.py list
   ```

   `doctor` checks executable discovery, the root trust entry and the canonical
   hook command. It makes no API calls and does not check login/model access. A
   custom hook wrapper may work but is not recognized by this conservative check;
   use the generated entry. `FREEHAND_BIN=/absolute/path/to/freehand` overrides
   executable lookup; otherwise PATH and `~/.local/bin/freehand` are searched.

## Interactive use

```sh
freehand --model gpt-6.2-astra --effort high
```

Then use `/recon` to inspect and plan, or ask for one campaign round. For a deep
campaign, `/recon-deepthink` requires a phase, goal, step, context and explicit
budget; after ideation the human picks the lines. These are **prompt shortcuts**,
not automatic, tested replacements for every Claude workflow.

The allocation mirrors Claude's heavy-thinker/supporting-role split:

| Work | Freehand model |
|---|---|
| Ordinary thinkers and deep mathematical sittings | **Astra, maximum effort** |
| Short ideation, triage and independent refereeing | **Sol** |
| Orchestration, building, fidelity review and literature/Mathlib scouting | **Sol** |

Thus the Claude recipes' Fable sittings become Astra sittings, and their Opus
ideation/triage/referee stages become Sol stages. Short ideation explicitly uses
`thinker --model sol --effort high`; it does not change the deep-thinker default.
Model choices and efforts are explicit; role files' Claude-specific front matter
is stripped rather than interpreted.

## Headless workers

The main session coordinates workers using a small Python launcher. It embeds the
current shared manual and role body in the task and gives the worker explicit
boundaries. It launches a fresh `freehand --json -p -` process, with the prompt on
stdin, rooted at this repository regardless of the caller's current directory.
It neither implements the Claude workflow engine nor changes the ledger itself.

Preview an assignment without contacting a model or writing run logs:

```sh
python3 tools/freehand/fleet.py run thinker --label t1 \
  --task 'For the supplied step, compile one Lean probe from checked declarations and report the next formal blocker.'
```

After the parent has selected a step, coordinated, leased it and assigned exact
inputs/outputs, launch the approved assignment:

```sh
python3 tools/freehand/fleet.py run thinker --label t1 \
  --task-file /tmp/recon-t1.md --timeout 1800 --execute
```

The assignment should name the step, angle, input files, output file(s), lease
holder, permitted desk/gate operations and stopping condition. Use `--task-file -`
to read from stdin. `--model astra` or `--model sol` overrides the role default;
`--effort` overrides its effort. The wall-clock limit defaults to 1800 seconds, plus up to ten seconds of shutdown grace.
`--execute` is explicit because a run may spend money/use subscription quota.
Execution refuses missing folder trust or protection-hook configuration.

When orchestrating from a shell tool with a shorter deadline, start the launcher
with `nohup`, retain its PID and output log, and poll until its report appears.
Do not confuse the parent tool's timeout with the worker budget: abruptly killing
the launcher can leave a worker running. Workers themselves must not detach jobs.

Each invocation gets its own `.freehand/runs/<timestamp>-<label>-<suffix>/` with:

- `request.json`: the exact assignment, role, model, effort and command;
- `events.jsonl` and `stderr.log`: local Freehand output;
- `result.json`: exit code, timeout/interrupt flags and the final Freehand report.

Logs may contain sensitive project text; they are gitignored, not artifacts to
publish. Put durable research in `notes/` and Lean drafts in `Scratch/`. A zero
exit means the worker returned a completed report on the requested model, **not**
that any mathematical claim is checked. Exit 124 indicates timeout; 130 indicates
an interrupt. A nonzero process exit, missing result, wrong model or unfinished
status is treated as failure. Inspect logs and partial artifacts before retrying.

Workers do not recursively launch agents. Parallelize only independent tasks
with disjoint output files. The parent reads reports, advances the recipe, owns
borg/leases, and ships results under the existing policy. A time limit is not a
hard token/spend cap. On timeout/interrupt the launcher sends SIGINT first so
Freehand can clean up its active shell job, then escalates to SIGTERM/SIGKILL. A
forced kill or deliberately detached job can still leave child processes behind;
inspect them before retrying. Workers are instructed not to detach jobs.

## Protection limits

Freehand runs shell commands with your permissions; it has no sandbox or
per-command approval prompt. Installing the `pre_bash` bridge restores the
existing **heuristic** accident guard for commands issued from this clone and
its subdirectories. It does not inspect commands issued from other working
folders, confine an agent, add a new theorem checker, or make local output trusted.
The bridge fails closed on malformed events or adapter errors and delegates policy
to the unchanged `tools/hooks/protect.py`. It is not a replacement for review, CI
(`audit.py --clean` and `ci_policy.py`) or branch protection.

The launcher's setup check does not affect someone launching `freehand` directly;
those sessions also need the human-installed hook. Do not ask an agent to install,
remove or bypass hooks. Human-only approvals, trusted-file changes, labels and
pushes to `main` remain human-only.

## Tests

```sh
python3 -m pytest tools/freehand -q   # fake CLI + real guard; no paid model calls
python3 -m pytest tools/tests -q      # existing suite, includes Lean builds
```

These tests do not activate user hooks, change trust, run a research campaign or
claim model availability. New adapter tests live outside the protected
`tools/tests/` directory; the existing trusted tools and tests are unchanged.
