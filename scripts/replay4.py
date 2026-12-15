"""Check the frozen Lema index, the new notes, arithmetic and reports. Run from repo root."""
import csv
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, lcm, ceil
from pathlib import Path
import re
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Enable assertion checking")

def rows(file):
    with open(file, encoding="utf-8-sig", newline="") as src:
        items = list(csv.DictReader(src))
    table = {r["declaracion_lean"]:r for r in items}
    assert len(items) == len(table) == 813
    return table

def read(path):
    return Path(path).read_text(encoding="utf-8")

index = rows("indice.csv")
track = rows("seguimiento.csv")
lema = rows("verification/lema-index.csv")
assert index.keys() == track.keys() == lema.keys()
assert len({r["problema"] for r in index.values()}) == 522
for key, data in index.items():
    record = lema[key]
    assert record["problema"] == data["problema"] == track[key]["problema"]
    assert record["enfoques_sugeridos"]
    _, block = read(data["archivo"]).split("## `"+key+"`")
    signature = block.split("```lean\n",1)[1].split("```",1)[0].strip()
    assert sha256(signature.encode("utf-8")).hexdigest() == record["sha256_firma_original"], key
print("Matched all 813 original signatures across 522 problem numbers.")

PR = "https://github.com/google-deepmind/formal-conjectures/pull/"
notes = json.loads(read("research/round4.json"))
assert set(notes) == {k for k,d in index.items() if 263 <= int(d["problema"]) <= 326}
assert len(notes)==50 and len({index[k]["problema"] for k in notes})==29
for key,(summary,base,own,other) in notes.items():
    d=track[key]
    assert d["trabajo"]==summary and d["nota"]=="research/"+base+".md", key
    assert Path(d["nota"]).is_file()
    assert d["pr_de_este_proyecto"] == (PR+str(own) if own else ""), key
    assert d["pr_externa"] == (PR+str(other) if other else ""), key
print("Cross-checked the 50 declaration-level records and PR links.")

cases = json.loads(read("verification/lema.json"))
for case in cases["263"][:2]:
    args, report = case["input"], case["output"]
    a, q, total = args["base"], 1, Fraction(0)
    assert len(report["pasos"])==len(args["denominadores"])
    for i,(b,row) in enumerate(zip(map(int,args["denominadores"]),report["pasos"])):
        assert i==row["n"] and gcd(q,b)==int(row["mcd"])
        total += Fraction(1,b)
        q=lcm(q,b)
        a*=a
        assert int(row["mcm"])==q
        assert Fraction(q,a)==Fraction(row["mcm_sobre_siguiente_escala"])
    assert total == Fraction(report["suma_parcial"])
    if "cota_cola" in args:
        assert ceil(1/(q*Fraction(args["cota_cola"])))==int(report["minimo_para_q"])
assert set(cases["263"][2]["output"]["pendientes"])=={"escaping","universal"}
assert cases["276"][0]["output"]["invariantes"][0]["residuo"]=="0"
assert cases["276"][1]["output"]["residuo"]=="0"
fc = read("verification/lema-fc.txt")
expected = {"Erdos276.no_cover_iff","Erdos288.finite_of_succ","Erdos288.exists_gt_two_iff_three"}
reports = re.findall(r"^'([^']+)' depends on axioms: \[(.*)\]$", fc, re.M)
assert len(reports)==3 and {key for key,ax in reports} == expected
assert all(set(ax.split(", ")) <= {"propext","Classical.choice","Quot.sound"} for key,ax in reports)
print("Recomputed both denominator checks and inspected all three upstream axiom lists.")
actual = subprocess.check_output([sys.executable, "research/check_lema.py"], encoding="utf8")
assert actual == read("verification/check_lema.txt")
print("Reproduced all finite calculations in verification/check_lema.txt.")
