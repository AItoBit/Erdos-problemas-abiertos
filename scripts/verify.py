# Verification utility from Laboratorio Matemático RSI, scripts/verify.py.
"""Compile an external witness for a frozen closed Lean proposition."""
import argparse
import json
import re
import secrets
import subprocess
import sys
from pathlib import Path

IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
FOUNDATIONS = {"propext", "Quot.sound", "Classical.choice"}


def run_check(args):
    report = {"status": "unverified", "goal": args.target, "theorem": args.theorem,
              "direction": "refutation" if args.refute else "proof", "commands": []}

    def run(argv, source=None):
        proc = subprocess.run(argv, input=source, capture_output=True, text=True,
                              timeout=args.timeout)
        output = proc.stdout + proc.stderr
        report["commands"].append({"argv": argv, "exit": proc.returncode, "output": output})
        if proc.returncode:
            raise ValueError("Command failed: " + " ".join(argv))
        return output

    try:
        for name in [args.spec_module, args.proof_module, args.target, args.theorem]:
            if not IDENT.fullmatch(name):
                raise ValueError("Use a qualified Lean name made of ordinary identifiers")
        report["toolchain"] = Path("lean-toolchain").read_text().strip()
        report["lean_version"] = run(["lake", "env", "lean", "--version"]).strip()
        run(["lake", "build", "+" + args.spec_module, "+" + args.proof_module])
        audit = "RSIWitness_" + secrets.token_hex(6)
        target = ("¬ " if args.refute else "") + "_root_." + args.target
        witness = (f"import {args.spec_module}\nimport {args.proof_module}\n"
                   f"theorem {audit} : {target} := @_root_.{args.theorem}\n"
                   f"#print axioms {audit}\n")
        report["audit_source"] = witness
        output = run(["lake", "env", "lean", "--stdin"], witness)
        match = re.search(r"'" + audit + r"' depends on axioms:\s*\[([^\]]*)\]", output)
        if match:
            axioms = sorted(x.strip() for x in match.group(1).split(",") if x.strip())
        elif "'" + audit + "' does not depend on any axioms" in output:
            axioms = []
        else:
            raise ValueError("The axiom report could not be read")
        report["axioms"] = axioms
        report["forbidden_axioms"] = sorted(set(axioms) - (set() if args.strict else FOUNDATIONS))
        report["status"] = "axioms_rejected" if report["forbidden_axioms"] else "kernel_checked"
    except (OSError, subprocess.TimeoutExpired, ValueError) as exc:
        report["error"] = str(exc)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("spec-module", "proof-module", "target", "theorem"):
        parser.add_argument("--" + flag, required=True)
    parser.add_argument("--strict", action="store_true")
    parser.add_argument("--refute", action="store_true")
    parser.add_argument("--timeout", type=int, default=900, help="Seconds per subprocess")
    args = parser.parse_args()
    result = run_check(args)
    print(json.dumps(result, ensure_ascii=False, indent=2))
    sys.exit(0 if result["status"] == "kernel_checked" else 1)
