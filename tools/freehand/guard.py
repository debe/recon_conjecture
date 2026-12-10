#!/usr/bin/env python3
"""Translate Freehand's user-installed pre_bash hook to the existing protection hook.

Install through the person's Freehand config, never by an agent. This adapter does
not change policy, install itself, or provide a sandbox. It covers this clone and
its subdirectories; install a separate hook entry for each other clone/worktree.
"""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
PROTECT = ROOT / "tools" / "hooks" / "protect.py"


def main() -> int:
    try:
        event = json.load(sys.stdin)
        if not isinstance(event, dict) or event.get("event") != "pre_bash":
            raise ValueError("expected a Freehand pre_bash event")
        cwd, command = event.get("cwd"), event.get("command")
        if not isinstance(cwd, str) or not Path(cwd).is_absolute():
            raise ValueError("expected an absolute cwd")
        if not isinstance(command, str):
            raise ValueError("expected a command string")
        # A global hook can serve many projects. Only guard commands issued from
        # this clone; commands from elsewhere are outside this adapter's scope.
        if not Path(cwd).resolve().is_relative_to(ROOT):
            return 0
        data = {"tool_name": "Bash", "tool_input": {"command": command}, "cwd": cwd}
        return subprocess.run(
            [sys.executable, str(PROTECT)], input=json.dumps(data), text=True,
            timeout=5, check=False,
        ).returncode
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        print(f"Freehand protection bridge refused the command: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
