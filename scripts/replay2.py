"""Reproduce the second round from the repository root with Python 3 and a C++17 compiler."""
from pathlib import Path
from subprocess import check_output, run
import sys
import tempfile


def compare(argv, reference):
    output = check_output(argv, text=True)
    if output.splitlines() != Path(reference).read_text().splitlines():
        raise ValueError(f"Different output for {reference}")
    print(f"Matched {reference}", flush=True)


if not __debug__:
    raise RuntimeError("Enable assertions for the certificate checks")
with tempfile.TemporaryDirectory() as work:
    binary = str(Path(work) / "prefix")
    run(["c++", "-std=c++17", "-O3", "research/totient49.cpp", "-o", binary], check=True)
    compare([binary], "research/totient49.txt")
    run(["c++", "-std=c++17", "-O3", "research/check141.cpp", "-o", binary], check=True)
    compare([binary], "verification/check141.txt")
for label, reference in [
    ("inverse51", "research/inverse51.txt"),
    ("check68", "research/check68.json"),
    ("check85", "research/check85.log"),
    ("check124", "verification/check124.txt"),
]:
    compare([sys.executable, f"research/{label}.py"], reference)
