"""Cross-check every named proof in the standalone project against its Lean output."""
import re
import sys
from pathlib import Path

allowed = {"Classical.choice", "propext", "Quot.sound"}
log = Path(sys.argv[1]).read_text()
reports = {}
for name, raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
    reports[name] = {a.strip() for a in raw.split(",")}
for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
    reports[name] = set()
modules = sorted(Path("ErdosResearch").glob("*.lean"))
imports = Path("ErdosResearch.lean").read_text().splitlines()
targets = set()
for path in modules:
    assert "import ErdosResearch." + path.stem in imports, path
    source = path.read_text()
    ns, = re.findall(r"^namespace (\S+)$", source, re.M)
    for name in re.findall(r"^(?:theorem|lemma) (\S+)", source, re.M):
        targets.add(ns + "." + name)
if not targets or targets != reports.keys():
    raise SystemExit(f"Absent or unexpected reports: {targets ^ reports.keys()}")
for name, axioms in sorted(reports.items()):
    if axioms - allowed:
        raise SystemExit(f"Unexpected dependencies for {name}: {axioms - allowed}")
print(f"Verified the axiom lists of all {len(targets)} named results in {len(modules)} modules.")
