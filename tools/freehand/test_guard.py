"""Test the event bridge against the existing protection hook without running commands."""
import json
from pathlib import Path
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[2]
GUARD = Path(__file__).with_name("guard.py")


def call(data):
    return subprocess.run([sys.executable, str(GUARD)], input=json.dumps(data),
                          text=True, capture_output=True)


def event(command, cwd=ROOT):
    return {"event": "pre_bash", "cwd": str(cwd), "command": command}


@pytest.mark.parametrize("command", [
    "python3 tools/desk.py approve found_iso_hypomorphic",
    "echo x > ledger/events.jsonl",
    "sed -i s/a/b/ lean/Recon/Basic.lean",
    "python3 -c 'import desk'",
    "gh pr edit 1 --add-label trusted-change",
    "git push origin HEAD:main",
    "echo x > .claude/settings.json",
])
def test_protected_commands_are_blocked(command):
    result = call(event(command))
    assert result.returncode == 2
    assert "BLOCKED" in result.stderr


@pytest.mark.parametrize("command", [
    "python3 tools/desk.py summary",
    "cat ledger/events.jsonl",
    "python3 tools/gate.py precheck x lean/Recon/Scratch/x/b1.lean",
    "echo sketch > notes/sketches/x/t1.md",
])
def test_allowed_commands_pass(command):
    assert call(event(command)).returncode == 0


def test_subdirectory_scope():
    assert call(event("rm Recon/Basic.lean", ROOT / "lean")).returncode == 2


def test_unrelated_project_is_untouched(tmp_path):
    assert call(event("echo x > ledger/events.jsonl", tmp_path)).returncode == 0


@pytest.mark.parametrize("data", [[], {}, {"event": "post_bash"},
                                  {"event": "pre_bash", "cwd": ".", "command": "pwd"},
                                  {"event": "pre_bash", "cwd": str(ROOT), "command": None}])
def test_malformed_events_fail_closed(data):
    assert call(data).returncode == 2


def test_invalid_json_fails_closed():
    result = subprocess.run([sys.executable, str(GUARD)], input="{", text=True, capture_output=True)
    assert result.returncode == 2
