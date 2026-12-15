"""Audit the local statement adapters, including dependencies on external proofs."""
import re
import sys
from pathlib import Path

src, log = (Path(s).read_text() for s in sys.argv[1:])
ns, = re.findall(r"^namespace (\S+)$", src, re.M)
expected = {ns + "." + n for n in re.findall(r"^(?:theorem|lemma) (\S+)", src, re.M)}
reports = {n: {a.strip() for a in raw.split(",")} for n, raw in
           re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)}
for n in re.findall(r"'([^']+)' does not depend on any axioms", log):
    reports[n] = set()
if not expected or expected != reports.keys():
    raise SystemExit(f"Missing or unexpected reports: {expected ^ reports.keys()}")
for n, axioms in reports.items():
    extra = axioms - {"Classical.choice", "propext", "Quot.sound"}
    if extra:
        raise SystemExit(f"Unexpected dependencies for {n}: {extra}")
print(f"Verified the axiom lists of all {len(expected)} results in {ns}.")
