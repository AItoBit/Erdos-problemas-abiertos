"""Reproduce Ilia Pauzner's two proofs from pinned public source, without catalogue holes."""
import sys
import re
from hashlib import sha256
from pathlib import Path

n, path, output = sys.argv[1:]
checksums = {
    "282": "1da322d8374f9d7a3b5c7a0029ba8dd15de912af13143142b7f14653218f2aad",
    "308": "bcf97bfa83bc9b0cbb3b3ecaa407a7fff7f7d2a9e188a7ab3a47a46f130a5e4c",
}
raw = Path(path).read_bytes()
if sha256(raw).hexdigest() != checksums[n]:
    raise RuntimeError("Unexpected revision")
s = raw.decode("utf-8")
if n == "282":
    body = s[s.index("noncomputable def greedyUnitFractionRem"):s.index("@[category test")]
    body += s[s.index("section GrahamCounterexample"):s.index("@[category test", s.index("end GrahamCounterexample"))]
else:
    body = s[s.index("def IsRepresentable"):s.index("set_option linter.style.formal_proof_palomar")]
    body += s.split("namespace Erdos308\nsection\n",1)[1].split("\nend\nend Erdos308")[0]
body = re.sub(r"@\[category [^\]]*\]\s*", "", body)
if re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|run_cmd)\b", body):
    raise RuntimeError("Unexpected admission or execution primitive")
Path(output).write_text(s[:s.index("\nmodule")] +
    "\n/- Proof by Ilia Pauzner. Extracted from the revision pinned in the workflow. -/\n"
    "import Mathlib\nopen Filter Real\nnamespace Erdos" + n + "\n" +
    body + "\nend Erdos" + n + "\n", encoding="utf-8")
