# Joining the fleet

You run your own Claude Code or Freehand fleet on your own machine. Results reach the shared
library through pull requests that CI re-verifies from scratch, so nothing about your machine has to
be trusted. Read `CLAUDE.md` first; it is the operating manual your agents follow too.
Both harnesses use the [Lean-first research contract](docs/lean-first.md): build
from checked dependencies and address concrete formal blockers, rather than
accumulating paper-only arguments.

## One-time setup

1. **Access.** A maintainer adds you as a collaborator (write access: you push branches and
   lease refs; `main` takes PRs only).
2. **Clone and fetch Mathlib** (about 7 GB, a few minutes):
   ```sh
   git clone https://github.com/debe/recon_conjecture && cd recon_conjecture
   cd lean && lake exe cache get && lake build Recon && cd ..
   python3 -m pip install networkx pytest
   ```
3. **Identity.** Your GitHub handle names your leases and your approvals:
   ```sh
   git config recon.handle <your-github-handle>
   ```
   To approve root statements, a maintainer adds your handle to `.github/maintainers.txt`
   (a `trusted-change` PR).
4. **Live view (optional).** Ask a maintainer for a publisher token and save it:
   ```sh
   mkdir -p ~/.config/recon && chmod 700 ~/.config/recon
   (umask 077; printf %s '<token>' > ~/.config/recon/live.token)
   python3 tools/live.py ping
   ```
   The maintainer adds the token's SHA-256 to the relay (`relay/README.md`).
5. **Borg (recommended).** Fleets on different machines message each other through borg
   (CLAUDE.md §12). Install borg, then join the `recon` team collective with the
   ticket a maintainer sends you:
   ```sh
   borg mesh join <ticket> --paths ~/path/to/recon_conjecture --apply
   borg service install
   ```
6. **nauty (optional).** `sudo apt install nauty` makes small-graph searches exhaustive up
   to n = 10.

## Choose a harness

- **Claude Code:** the existing `.claude/` agents, hooks and saved workflows work as before.
- **Freehand + Astra/Sol:** follow [`docs/freehand.md`](docs/freehand.md), including the
  human-installed protection hook. Freehand loads `AGENTS.md`; the same `CLAUDE.md`
  policy still applies. Its skill and CLI launcher replace runtime-specific workflow calls.

## A round

```sh
git switch main && git pull
# Pick one harness after its setup is complete:
claude            # "run a campaign round", or work on one step; see CLAUDE.md §9
# freehand --model gpt-6.2-astra --effort high
```

The fleet ships its own results with `python3 tools/ship.py "<title>"`: audit, branch,
commit, PR, wait for CI, merge on green. CI on the PR is the verdict, and branch protection
on `main` lets nothing else in. A PR that changes trusted files needs the `trusted-change`
label from a maintainer; until then CI fails and ship stops and says so.

## Tests

`python3 -m pytest tools/tests -q` (about 4 minutes: the gate tests compile Lean).
Freehand adapter tests: `python3 -m pytest tools/freehand -q` (offline; no model calls).
