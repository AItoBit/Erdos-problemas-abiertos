"""Recompute the finite certificates from 168 to 261."""
from pathlib import Path
import subprocess
import sys
import tempfile

def verify(args, path):
    output = subprocess.check_output(args, text=True)
    if output.splitlines() != Path(path).read_text().splitlines():
        raise ValueError(f"Different output for {path}")
    print(f"Matched {path}", flush=True)

with tempfile.TemporaryDirectory() as work:
    binary = str(Path(work) / "sweep")
    subprocess.run(["c++", "-std=c++17", "-O3", "research/check168.cpp", "-o", binary], check=True)
    verify([binary], "verification/check168.txt")
verify([sys.executable, "research/interval168.py"], "verification/interval168.txt")
verify([sys.executable, "research/check170.py"], "verification/check170.txt")
verify([sys.executable, "research/check203.py"], "verification/check203.txt")
subprocess.run([sys.executable, "research/thresholds.py"], check=True)
with tempfile.TemporaryDirectory() as work:
    binary = str(Path(work) / "sieve")
    subprocess.run(["c++", "-std=c++17", "-O3", "research/check205.cpp", "-o", binary], check=True)
    verify([binary], "verification/check205.txt")
verify([sys.executable, "research/check217.py"], "verification/check217.txt")
with tempfile.TemporaryDirectory() as work:
    for number, path in [(217,"nine217"),(218,"check218")]:
        binary = str(Path(work) / f"check{number}")
        subprocess.run(["c++", "-std=c++17", "-O3", f"research/check{number}.cpp",
                        "-o", binary], check=True)
        verify([binary], f"verification/{path}.txt")
verify([sys.executable, "research/check241.py"], "verification/check241.txt")
verify([sys.executable, "research/check249.py"], "verification/check249.txt")
with tempfile.TemporaryDirectory() as work:
    for name in ("check261","branch261"):
        binary = str(Path(work) / name)
        subprocess.run(["c++", "-std=c++17", "-O3", f"research/{name}.cpp",
                        "-o", binary], check=True)
        verify([binary], f"verification/{name}.txt")
