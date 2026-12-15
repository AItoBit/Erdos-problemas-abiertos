"""Use the exact original proof up to E269.not_rational, with the archived definitions."""
from hashlib import sha256
from pathlib import Path
import re
import sys

raw = Path(sys.argv[1]).read_bytes()
if sha256(raw).hexdigest() != "cccb1f1374fb5ce1b6263c3ebdd545e298f47c66bf9c777a0816ffbb5fb1c084":
    raise ValueError("Unexpected source")
src = raw.decode("utf8")
proof = src[src.index("/-"):src.index("theorem OMA.disproof")]
if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|run_cmd|native_decide)\b", proof):
    raise ValueError("Unexpected dependency")
defs = Path("bridges/269/Definitions.lean").read_text(encoding="utf8")
Path(sys.argv[2]).write_text(defs+"\n"+proof, encoding="utf8")
