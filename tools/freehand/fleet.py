#!/usr/bin/env python3
"""Launch one bounded Freehand worker using the shared fleet roles and Astra/Sol.

No third-party dependencies. `run` previews by default; --execute starts a worker.
It does not lease, approve, submit, commit, or ship on behalf of the main session.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import subprocess
import sys
import uuid

ROOT = Path(__file__).resolve().parents[2]
CONFIG = ROOT / ".freehand" / "fleet.json"
GUARD = ROOT / "tools" / "freehand" / "guard.py"
ROLES = ("strategist", "thinker", "builder", "red-team", "fidelity-reviewer", "librarian")
EFFORTS = ("none", "low", "medium", "high", "xhigh", "max")


def load_config() -> dict:
    data = json.loads(CONFIG.read_text())
    if not isinstance(data, dict):
        raise ValueError("fleet.json must contain a JSON object")
    models, roles = data.get("models"), data.get("roles")
    if (not isinstance(models, dict) or not isinstance(roles, dict)
            or set(models) != {"astra", "sol"} or set(roles) != set(ROLES)):
        raise ValueError("fleet.json must define Astra, Sol and the six shared roles")
    for alias, slug in models.items():
        if not isinstance(slug, str) or not re.fullmatch(r"gpt-[0-9]+(?:\.[0-9]+)?-" + alias, slug):
            raise ValueError(f"invalid {alias} model slug: {slug!r}")
    for role, settings in roles.items():
        if (not isinstance(settings, dict) or settings.get("model") not in models
                or settings.get("effort") not in EFFORTS):
            raise ValueError(f"invalid model or effort for {role}")
    return data


def role_body(role: str) -> str:
    lines = (ROOT / ".freehand" / "agents" / f"{role}.md").read_text().splitlines()
    if lines and lines[0].strip() == "---":
        end = next((i for i in range(1, len(lines)) if lines[i].strip() == "---"), None)
        if end is None:
            raise ValueError(f"unclosed front matter in role {role}")
        lines = lines[end + 1:]
    body = "\n".join(lines).strip()
    if not body:
        raise ValueError(f"empty role {role}")
    return body


def executable() -> str | None:
    override = os.environ.get("FREEHAND_BIN")
    if override:
        return shutil.which(os.path.expanduser(override))
    return shutil.which("freehand") or shutil.which(str(Path.home() / ".local/bin/freehand"))


def user_settings() -> dict:
    home = Path(os.environ.get("FREEHAND_HOME", str(Path.home() / ".freehand"))).expanduser()
    path = home / "config.json"
    if not path.exists():
        return {}
    settings = json.loads(path.read_text())
    if not isinstance(settings, dict):
        raise ValueError(f"{path} must contain a JSON object")
    return settings


def hook_config() -> dict:
    return {"hooks": {"pre_bash": [{
        "command": shlex.join([sys.executable, str(GUARD)]), "timeout_s": 10,
    }]}}


def guard_enabled(settings: dict) -> bool:
    hooks = settings.get("hooks", {})
    entries = hooks.get("pre_bash", []) if isinstance(hooks, dict) else []
    if isinstance(entries, (str, dict)):
        entries = [entries]
    if not isinstance(entries, list):
        return False
    for entry in entries:
        command = entry.get("command", "") if isinstance(entry, dict) else entry
        if not isinstance(command, str):
            continue
        try:
            words = shlex.split(command)
            if (len(words) == 2 and re.fullmatch(r"python(?:3(?:\.\d+)?)?", Path(words[0]).name)
                    and Path(words[1]).is_absolute() and Path(words[1]).resolve() == GUARD):
                return True
        except ValueError:
            continue
    return False


def readiness() -> list[str]:
    problems = []
    if not executable():
        problems.append("Freehand not found; install freehand-ai or set FREEHAND_BIN")
    for path in (GUARD, ROOT / "tools/hooks/protect.py", ROOT / "AGENTS.md", ROOT / "CLAUDE.md"):
        if not path.is_file():
            problems.append(f"Required project file is missing: {path}")
    for role in ROLES:
        role_body(role)
    settings = user_settings()
    projects = settings.get("projects", {})
    if not isinstance(projects, dict) or projects.get(str(ROOT)) != "trusted":
        problems.append("Human action: open Freehand in this clone and decide whether to trust it")
    if not guard_enabled(settings):
        problems.append("Human action: merge `fleet.py hook-config` into the user Freehand config; see docs/freehand.md")
    return problems


def prompt_for(role: str, label: str, task: str, timeout: int) -> str:
    return f"""You are one Freehand worker in the reconstruction proof fleet.
Role: {role}. Label: {label}. Parent-imposed wall-clock limit: {timeout} seconds.

Read AGENTS.md and follow the shared operating manual below. Freehand has bash;
use shell commands in place of the role's named Claude tools. Claude Workflow and
Task calls are not available. Your model was selected explicitly by the launcher.

Worker boundaries (apply even when a role describes main-session duties):
- Work only on this assignment and the output paths assigned in it. Do not start
  other agents or detached jobs, message borg, commit, push, open PRs or ship.
- The parent owns the lease: do not acquire or release one. If it supplies a holder,
  heartbeat with desk.py beat at the start and every 30 minutes. Stop on lease loss.
- Do not edit trusted files by hand, approve statements, set labels, or alter user
  settings, trust decisions or hooks. The existing desk/gate CLIs remain available
  for the operations this assignment authorizes.
- Stop within the time budget, saving partial work early. Report the exact files,
  commands/verdicts, missing lemmas and stopping reason. Paper work stays a sketch;
  a local gate ACCEPTED is a submission, not a checked result on main.

<shared_operating_manual>
{(ROOT / 'CLAUDE.md').read_text().strip()}
</shared_operating_manual>

<role_instructions>
{role_body(role)}
</role_instructions>

<assignment>
{task.strip()}
</assignment>
"""


def plan(args: argparse.Namespace, config: dict, task: str) -> dict:
    role = config["roles"][args.role]
    model = config["models"][args.model or role["model"]]
    effort = args.effort or role["effort"]
    command = [executable() or "freehand", "--model", model, "--effort", effort]
    if args.provider:
        command += ["--provider", args.provider]
    command += ["--json", "-p", "-"]
    return {"role": args.role, "label": args.label, "model": model, "effort": effort,
            "cwd": str(ROOT), "timeout_s": args.timeout, "command": command,
            "prompt": prompt_for(args.role, args.label, task, args.timeout)}


def stop(proc: subprocess.Popen) -> None:
    # Freehand handles SIGINT by cleaning up its active bash job (which has its
    # own process group). Give it that chance before terminating the CLI group.
    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(proc.pid, sig)
        except ProcessLookupError:
            proc.wait()
            return
        try:
            proc.wait(timeout=5)
            return
        except subprocess.TimeoutExpired:
            continue
    proc.wait()


def execute(job: dict) -> int:
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    out = ROOT / ".freehand" / "runs" / f"{stamp}-{job['label']}-{uuid.uuid4().hex[:8]}"
    out.mkdir(parents=True, mode=0o700)
    (out / "request.json").write_text(json.dumps(job, indent=2) + "\n")
    print(f"Starting {job['role']} on {job['model']}; local logs: {out}", flush=True)
    interrupted = False
    timed_out = False
    def terminated(signum, frame):
        raise KeyboardInterrupt

    # A launcher started from a background shell may inherit ignored SIGINT.
    # Reset it before exec so Freehand can receive the graceful stop signal.
    previous_int = signal.signal(signal.SIGINT, signal.default_int_handler)
    previous_term = signal.signal(signal.SIGTERM, terminated)
    try:
        with (out / "events.jsonl").open("w") as stdout, (out / "stderr.log").open("w") as stderr:
            proc = subprocess.Popen(job["command"], cwd=ROOT, stdin=subprocess.PIPE,
                                    stdout=stdout, stderr=stderr, text=True, start_new_session=True)
            try:
                proc.communicate(input=job["prompt"], timeout=job["timeout_s"])
            except subprocess.TimeoutExpired:
                timed_out = True
                stop(proc)
            except KeyboardInterrupt:
                interrupted = True
                stop(proc)
    finally:
        signal.signal(signal.SIGINT, previous_int)
        signal.signal(signal.SIGTERM, previous_term)
    result = None
    with (out / "events.jsonl").open() as events:
        for line in events:
            try:
                event = json.loads(line)
            except ValueError:
                continue
            if isinstance(event, dict) and event.get("type") == "result":
                result = event
    rc = 130 if interrupted else 124 if timed_out else proc.returncode
    if rc == 0 and (not result or result.get("status") != "done" or result.get("model") != job["model"]):
        rc = 1
    rc = rc if rc >= 0 else 128 - rc
    report = {"exit_code": rc, "timed_out": timed_out, "interrupted": interrupted, "result": result}
    (out / "result.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"Worker exit {rc}; report: {out / 'result.json'}")
    if result and result.get("summary"):
        print(result["summary"])
    elif rc:
        print("No completed report; inspect the local logs and any partial output files.", file=sys.stderr)
    return rc


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    commands.add_parser("list", help="list role/model mappings; no API calls")
    commands.add_parser("doctor", help="check CLI, trust and hook settings; no API calls")
    commands.add_parser("hook-config", help="print a fragment for the human to merge; never install it")
    run = commands.add_parser("run", help="preview one worker, or launch it with --execute")
    run.add_argument("role", choices=ROLES)
    run.add_argument("--label", required=True, help="unique output label: letters, digits, underscores, hyphens")
    task = run.add_mutually_exclusive_group(required=True)
    task.add_argument("--task")
    task.add_argument("--task-file", type=Path, help="UTF-8 assignment file; - reads stdin")
    run.add_argument("--model", choices=("astra", "sol"), help="override the role's model alias")
    run.add_argument("--effort", choices=EFFORTS)
    run.add_argument("--provider", choices=("openai-responses", "openai-chat", "copilot"),
                     help="otherwise inherit the person's Freehand provider configuration")
    run.add_argument("--timeout", type=int, default=1800, help="wall-clock seconds; default 1800")
    run.add_argument("--execute", action="store_true", help="start a paid run; default is preview only")
    args = parser.parse_args(argv)
    try:
        config = load_config()
        if args.action == "list":
            for name, role in config["roles"].items():
                print(f"{name:18} {config['models'][role['model']]:18} {role['effort']}")
            return 0
        if args.action == "hook-config":
            print(json.dumps(hook_config(), indent=2))
            return 0
        if args.action == "doctor":
            problems = readiness()
            print(f"Freehand: {executable() or 'not found'}")
            for problem in problems:
                print(f"NOT READY: {problem}")
            if not problems:
                print("Local setup ready. Authentication/model access have not been tested.")
            return int(bool(problems))
        if not re.fullmatch(r"[a-z][a-z0-9_-]{0,63}", args.label) or args.timeout < 1:
            raise ValueError("use a lowercase label starting with a letter and a positive timeout")
        text = args.task if args.task is not None else (
            sys.stdin.read() if str(args.task_file) == "-" else args.task_file.read_text(encoding="utf-8"))
        if not text.strip():
            raise ValueError("assignment must not be empty")
        job = plan(args, config, text)
        if not args.execute:
            print(json.dumps(job, indent=2))
            return 0
        problems = readiness()
        if problems:
            raise ValueError("\n".join(problems))
        return execute(job)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        print(f"Freehand fleet: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
