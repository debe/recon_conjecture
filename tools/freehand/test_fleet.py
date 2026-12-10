"""Offline tests: a fake Freehand CLI, never credentials or paid requests."""
import importlib.util
import json
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("recon_freehand_fleet", Path(__file__).with_name("fleet.py"))
fleet = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(fleet)


@pytest.fixture
def setup(tmp_path, monkeypatch):
    root = tmp_path / "repo with spaces"
    (root / ".freehand").mkdir(parents=True)
    (root / ".claude/agents").mkdir(parents=True)
    (root / "CLAUDE.md").write_text("The Lean gate is the only judge.\n")
    (root / "AGENTS.md").write_text("Read CLAUDE.md.\n")
    for role in fleet.ROLES:
        (root / ".claude/agents" / f"{role}.md").write_text(
            f"---\nname: {role}\nmodel: fable\ntools: Read, Write\n---\nBody for {role}.\n")
    (root / ".freehand/agents").symlink_to("../.claude/agents", target_is_directory=True)
    config = root / ".freehand/fleet.json"
    config.write_text((ROOT / ".freehand/fleet.json").read_text())
    guard = root / "tools/freehand/guard.py"
    guard.parent.mkdir(parents=True)
    guard.write_text("# fake guard path for configuration tests\n")
    (root / "tools/hooks").mkdir()
    (root / "tools/hooks/protect.py").write_text("# fake policy path\n")
    home = tmp_path / "user settings"
    home.mkdir()
    monkeypatch.setattr(fleet, "ROOT", root)
    monkeypatch.setattr(fleet, "CONFIG", config)
    monkeypatch.setattr(fleet, "GUARD", guard)
    monkeypatch.setenv("FREEHAND_HOME", str(home))
    cli = tmp_path / "fake freehand"
    cli.write_text(f"#!{sys.executable}\n" + '''
import json, os, signal, subprocess, sys, time
from pathlib import Path
prompt = sys.stdin.read()
Path(os.environ["CAPTURE"]).write_text(json.dumps({"args": sys.argv[1:], "cwd": os.getcwd(), "prompt": prompt}))
mode = os.environ.get("FAKE_MODE", "success")
if mode == "shell":
    child = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)"], start_new_session=True)
    Path(os.environ["CAPTURE"] + ".pid").write_text(str(child.pid))
    try:
        child.wait()
    except KeyboardInterrupt:
        os.killpg(child.pid, signal.SIGKILL)
        child.wait()
        Path(os.environ["CAPTURE"] + ".cleaned").write_text("yes")
        sys.exit(130)
if mode == "sleep":
    time.sleep(60)
if mode == "nonzero":
    sys.exit(7)
if mode == "missing":
    print("not a final result")
    sys.exit(0)
model = sys.argv[sys.argv.index("--model") + 1]
print(json.dumps({"type": "text", "delta": "working"}))
print(json.dumps({"type": "result", "status": "error" if mode == "unfinished" else "done",
                  "model": "wrong-model" if mode == "wrong-model" else model,
                  "summary": "Fake report, not a mathematical result."}))
''')
    cli.chmod(0o700)
    monkeypatch.setenv("FREEHAND_BIN", str(cli))
    monkeypatch.setenv("CAPTURE", str(tmp_path / "capture.json"))
    return root, home, tmp_path / "capture.json"


def ready(home):
    settings = {"projects": {str(fleet.ROOT): "trusted"}, **fleet.hook_config()}
    (home / "config.json").write_text(json.dumps(settings))


def test_shared_roles_are_a_symlink():
    path = ROOT / ".freehand/agents"
    assert path.is_symlink()
    assert path.resolve() == (ROOT / ".claude/agents").resolve()


def test_real_model_mapping():
    data = json.loads((ROOT / ".freehand/fleet.json").read_text())
    assert data["roles"]["thinker"] == {"model": "astra", "effort": "max"}
    assert all(v["model"] == "sol" for role, v in data["roles"].items() if role != "thinker")
    assert set(data["roles"]) == set(fleet.ROLES)


def test_preview_has_no_side_effects(setup, capsys):
    root, home, capture = setup
    assert fleet.main(["run", "thinker", "--label", "t1", "--task", "Read a sketch."]) == 0
    job = json.loads(capsys.readouterr().out)
    assert job["model"] == "gpt-6.2-astra"
    assert job["effort"] == "max"
    assert job["command"][-3:] == ["--json", "-p", "-"]
    assert job["cwd"] == str(root)
    assert "Body for thinker." in job["prompt"]
    assert "The Lean gate is the only judge." in job["prompt"]
    assert "model: fable" not in job["prompt"]
    assert "tools: Read" not in job["prompt"]
    assert not capture.exists()
    assert not (root / ".freehand/runs").exists()
    assert not (home / "config.json").exists()


def test_file_and_model_override(setup, tmp_path, capsys):
    task = tmp_path / "assignment.md"
    task.write_text("A light literature-indexing task.")
    assert fleet.main(["run", "thinker", "--label", "index", "--task-file", str(task),
                       "--model", "sol", "--effort", "low", "--provider", "copilot"]) == 0
    job = json.loads(capsys.readouterr().out)
    assert job["model"] == "gpt-6.2-sol"
    assert job["effort"] == "low"
    assert "copilot" in job["command"]
    assert "A light literature-indexing task." in job["prompt"]


def test_task_from_stdin(setup, monkeypatch, capsys):
    import io
    monkeypatch.setattr(sys, "stdin", io.StringIO("Read from stdin."))
    assert fleet.main(["run", "red-team", "--label", "r1", "--task-file", "-"]) == 0
    assert "Read from stdin." in json.loads(capsys.readouterr().out)["prompt"]


def test_doctor_and_run_require_human_setup(setup, capsys):
    root, home, capture = setup
    assert fleet.main(["doctor"]) == 1
    assert "Human action" in capsys.readouterr().out
    assert fleet.main(["run", "builder", "--label", "b1", "--task", "Test", "--execute"]) == 2
    assert not capture.exists()
    assert not (root / ".freehand/runs").exists()
    assert not (home / "config.json").exists()
    ready(home)
    assert fleet.main(["doctor"]) == 0


@pytest.mark.parametrize("value", [None, [], "broken", {"pre_bash": 1}, {"pre_bash": [None]}])
def test_bad_hook_settings(value):
    assert not fleet.guard_enabled({"hooks": value})


def test_hook_config_quotes_spaces(setup):
    _, home, _ = setup
    settings = fleet.hook_config()
    assert fleet.guard_enabled(settings)
    entry = settings["hooks"]["pre_bash"][0]
    assert "'" in entry["command"]
    assert fleet.guard_enabled({"hooks": {"pre_bash": entry["command"]}})
    assert fleet.guard_enabled({"hooks": {"pre_bash": entry}})
    assert not (home / "config.json").exists()
    assert not fleet.guard_enabled({"hooks": {"pre_bash": "python3 /some/other/guard.py"}})


@pytest.mark.parametrize("extra", [["--label", "../escape"], ["--timeout", "0"], ["--task", " "]])
def test_invalid_assignment_does_not_launch(setup, extra):
    _, home, capture = setup
    ready(home)
    assert fleet.main(["run", "thinker", "--label", "t1", "--task", "Test", "--execute", *extra]) == 2
    assert not capture.exists()


def test_non_astra_sol_configuration_is_rejected(setup, capsys):
    config = json.loads(fleet.CONFIG.read_text())
    config["models"]["sol"] = "claude-fable"
    fleet.CONFIG.write_text(json.dumps(config))
    assert fleet.main(["list"]) == 2
    assert "invalid sol model" in capsys.readouterr().err


def test_execute_and_unique_logs(setup, monkeypatch, tmp_path):
    root, home, capture = setup
    ready(home)
    before = (home / "config.json").read_bytes()
    monkeypatch.chdir(tmp_path)
    args = ["run", "builder", "--label", "b1", "--task", "Read only.", "--execute"]
    assert fleet.main(args) == 0
    sent = json.loads(capture.read_text())
    assert sent["cwd"] == str(root)
    assert "Read only." in sent["prompt"]
    assert sent["args"][-1] == "-"  # task goes through stdin, not shell interpolation
    assert fleet.main(args) == 0
    reports = list((root / ".freehand/runs").glob("*/result.json"))
    assert len(reports) == 2
    for path in reports:
        report = json.loads(path.read_text())
        assert report["exit_code"] == 0
        assert report["result"]["model"] == "gpt-6.2-sol"
        assert (path.parent / "request.json").exists()
    assert (home / "config.json").read_bytes() == before


@pytest.mark.parametrize("mode,expected", [("nonzero", 7), ("missing", 1), ("wrong-model", 1), ("unfinished", 1)])
def test_worker_failures(setup, monkeypatch, mode, expected):
    root, home, _ = setup
    ready(home)
    monkeypatch.setenv("FAKE_MODE", mode)
    assert fleet.main(["run", "red-team", "--label", "r1", "--task", "Test", "--execute"]) == expected
    report = json.loads(next((root / ".freehand/runs").glob("*/result.json")).read_text())
    assert report["exit_code"] == expected


def test_worker_timeout(setup, monkeypatch):
    root, home, _ = setup
    ready(home)
    monkeypatch.setenv("FAKE_MODE", "sleep")
    assert fleet.main(["run", "thinker", "--label", "t1", "--task", "Test",
                       "--execute", "--timeout", "1"]) == 124
    report = json.loads(next((root / ".freehand/runs").glob("*/result.json")).read_text())
    assert report["timed_out"] is True
    assert report["result"] is None


@pytest.mark.parametrize("data", [[], {}, {"models": [], "roles": []},
                                  {"models": {"astra": "gpt-6-astra", "sol": "gpt-6-sol"},
                                   "roles": {role: None for role in fleet.ROLES}}])
def test_invalid_fleet_configuration_reports_an_error(setup, data, capsys):
    fleet.CONFIG.write_text(json.dumps(data))
    assert fleet.main(["list"]) == 2
    assert "Freehand fleet:" in capsys.readouterr().err


def test_missing_guard_is_not_ready(setup):
    _, home, capture = setup
    ready(home)
    fleet.GUARD.unlink()
    assert fleet.main(["doctor"]) == 1
    assert fleet.main(["run", "builder", "--label", "b1", "--task", "Test", "--execute"]) == 2
    assert not capture.exists()


def test_unclosed_role_front_matter(setup):
    (fleet.ROOT / ".freehand/agents/thinker.md").write_text("---\nmodel: sol\nMissing end.\n")
    assert fleet.main(["run", "thinker", "--label", "t1", "--task", "Test"]) == 2


def test_interrupt_stops_the_worker(setup, monkeypatch):
    root, home, _ = setup
    ready(home)
    stopped = []

    class InterruptedProcess:
        returncode = -15

        def communicate(self, **kwargs):
            raise KeyboardInterrupt

    monkeypatch.setattr(fleet.subprocess, "Popen", lambda *a, **k: InterruptedProcess())
    monkeypatch.setattr(fleet, "stop", lambda proc: stopped.append(proc))
    assert fleet.main(["run", "thinker", "--label", "t1", "--task", "Test", "--execute"]) == 130
    assert len(stopped) == 1
    report = json.loads(next((root / ".freehand/runs").glob("*/result.json")).read_text())
    assert report["interrupted"] is True


def test_timeout_allows_shell_job_cleanup(setup, monkeypatch):
    import os
    import signal

    _, home, capture = setup
    ready(home)
    monkeypatch.setenv("FAKE_MODE", "shell")
    try:
        assert fleet.main(["run", "thinker", "--label", "t1", "--task", "Test",
                           "--execute", "--timeout", "1"]) == 124
        assert Path(str(capture) + ".cleaned").read_text() == "yes"
    finally:
        pid_file = Path(str(capture) + ".pid")
        if pid_file.exists():
            try:
                os.killpg(int(pid_file.read_text()), signal.SIGKILL)
            except ProcessLookupError:
                pass


def test_stop_escalates_when_interrupt_is_ignored(monkeypatch):
    import signal
    import subprocess

    sent = []

    class StubbornProcess:
        pid = 123
        waits = 0

        def wait(self, timeout=None):
            self.waits += 1
            if self.waits < 3:
                raise subprocess.TimeoutExpired("fake", timeout)
            return -9

    monkeypatch.setattr(fleet.os, "killpg", lambda pid, sig: sent.append((pid, sig)))
    fleet.stop(StubbornProcess())
    assert sent == [(123, signal.SIGINT), (123, signal.SIGTERM), (123, signal.SIGKILL)]
