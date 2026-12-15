"""Run from the root of the repository with NumPy and SymPy installed."""
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise RuntimeError("The exact arithmetic tests use Python assertions.")
for case in ("cover7", "recheck7", "check9", "check10_11", "check17", "check409",
             "check1056", "test1142", "check1142"):
    source = "verification" if case == "recheck7" else "research"
    command = [sys.executable, f"{source}/{case}.py"]
    if case == "check1142":
        command.append("110")
    run = subprocess.run(command, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, check=True)
    if case == "test1142":
        if not run.stdout.strip().endswith("OK") or "Ran 2 tests" not in run.stdout:
            raise RuntimeError(run.stdout)
    elif run.stdout.splitlines() != Path(f"verification/{case}.txt").read_text().splitlines():
        raise RuntimeError(f"Different output for {case}\n{run.stdout[:600]}")
    print(f"{case} passed", flush=True)
