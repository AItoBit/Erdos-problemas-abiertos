"""Recompute both Erdős 168 certificates and the exact small ruler table for 170."""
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
