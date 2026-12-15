"""Reproduce the 15 December comparison. Run from the repository root with PyYAML."""
import argparse
import csv
import hashlib
import re
from collections import Counter
from pathlib import Path
import yaml

BASE = "14eb1c54bf0c1aa233582e763917bfcf506e9803"
PIN = "91804c04e56b45f7b1a8c398737b9df77a3118d8"
PR = "https://github.com/google-deepmind/formal-conjectures/pull/"
# Intersection of files touched in the four GitHub comparisons with the index.
TOUCHED = {
    15,18,19,21,36,65,66,78,126,138,165,168,170,188,217,243,263,282,295,
    311,321,322,338,340,345,358,361,367,377,382,393,400,420,422,472,475,503,
    509,510,539,554,602,626,629,649,663,685,695,704,743,757,779,787,805,827,
    876,886,897,917,930,931,939,943,995,1003,1011,1013,1032,1057,1074,1095,
    1111,1154,1182,1218
}
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("sources", type=Path, help="FormalConjectures/ErdosProblems at " + PIN)
parser.add_argument("database", type=Path, help="teorth/erdosproblems data/problems.yaml")
args = parser.parse_args()
raw = args.database.read_bytes()
assert hashlib.sha256(raw).hexdigest() == "a92eacc1744a93f20b66a8cc403f74d6c3553f9c8b1ea2857385d5e2bb0379cf"
db = {int(x["number"]): x for x in yaml.safe_load(raw)}
with open("indice.csv", encoding="utf-8-sig") as src:
    rows = list(csv.DictReader(src))
with open("research/external.csv", encoding="utf-8") as src:
    ext = {row["declaration"]: row for row in csv.DictReader(src)}
names = {x["declaracion_lean"] for x in rows}
assert len(rows) == len(names) == 813 and len({x["problema"] for x in rows}) == 522
assert ext.keys() <= names and len(ext) == 41

def compare(row):
    """Compare signature text and category, without claiming semantic equality."""
    n = int(row["problema"])
    name = row["declaracion_lean"]
    section = Path(row["archivo"]).read_text(encoding="utf-8").split("## `"+name+"`")
    assert len(section) == 2, name
    code = section[1].split("```lean\n")[1].split("```")[0]
    decl = re.search(r"(?m)^(?:theorem|lemma) +([^\s:({]+)", code)
    assert decl and name.endswith(decl[1]) and "category research open" in code, name
    url = row["fuente_lean"].replace(BASE, PIN)
    assert PIN in url and row["estado"] == "research open"
    if n not in TOUCHED:
        return row["estado"], "igual", url
    src = (args.sources / f"{n}.lean").read_text(encoding="utf-8")
    matches = list(re.finditer(r"(?m)^(?:theorem|lemma) +" + re.escape(decl[1]) + r"(?=[\s:({])", src))
    assert len(matches) == 1, name
    start = matches[0].start()
    attr = src[:start].rsplit("@[", 1)[-1].split("]")[0]
    status = re.search(r"category\s+(research (?:open|solved))", attr)
    assert status, name
    new, sep, _ = src[start:].partition(":= by")
    assert sep, name
    changed = new.split() != code[decl.start():].split()
    line = src.count("\n", 0, start) + 1
    return status[1], ("cambio" if changed else "igual"), url.split("#")[0]+f"#L{line}"

def contribution(n, name):
    """Scope of the result or reference. A PR can cover only part of a row."""
    other = ext.get(name, {}).get("existing_pr", "")
    submitted = ""
    summary, note = "pendiente", ""
    if other:
        summary, note = "referencia externa", "external"
    if n in (12,20,143,535):
        summary, note = "referencia externa", "early-results"
        other = PR + str({12:8654,20:8482,143:10545,535:8707}[n])
    if n in (5,7,9):
        summary, note = "parcial", str(n)
    if n in (10,11):
        summary, note = "parcial", "10-11"
    if n in (13,15,17,18,19):
        summary, note = ("cálculo finito" if n == 17 else "parcial"), "13-19"
    if n == 18:
        summary, note, submitted = "deducción a partir de fuente externa", "18", PR+"10569"
    if n in (21,23,25,28,30,32,33,36):
        summary, note = "parcial", "21-36"
        if n == 36:
            summary = "referencia externa"
            if name.endswith(".lower"):
                other = PR+"9297"
            if name.endswith(".upper"):
                other = PR+"9330"
    if n == 142 and name.endswith(".lower"):
        summary, note, submitted = "deducción a partir de fuente externa", "142", PR+"10565"
    if n == 409 and (name.endswith(".i") or name.endswith((".i.isBigO", ".i.isLittleO"))):
        summary, note, submitted = "búsqueda acotada y cotas superiores", "409", PR+"10566"
    if n == 422 and name.endswith(".growth_rate"):
        summary, note, other = "cota lineal si existe la sucesión", "422", PR+"8545"
    if n == 510:
        summary, note = "contraejemplo externo", "510"
    if n == 786:
        if name.endswith(".i"):
            summary, note = "refutación reproducida", "786"
        else:
            summary, note = "refutación escrita", "786-finite"
    if n in (995,996):
        summary, note = "reconstrucción de contraejemplo externo", "995-996"
    if n in (1056,1142):
        summary, note = "casos finitos", str(n)
        if name == "Erdos1056.erdos_1056":
            submitted = PR+"10564"
    if note:
        note = "research/"+note+".md"
        assert Path(note).is_file(), note
    return summary, note, submitted, other

out = []
for r in rows:
    num, name = int(r["problema"]), r["declaracion_lean"]
    state, changed, url = compare(r)
    record = db[num]
    out.append([num, name, state, changed, *contribution(num, name), url,
                record["status"]["state"], record["status"]["last_update"],
                record["formal_status"].get("url", ""), r["fuente_erdos"]])
assert {r[0] for r in out if r[2]=="research solved"} == {510,995}
assert sum(r[3]=="cambio" for r in out) == 12
with open("seguimiento.csv", "w", encoding="utf-8", newline="") as dest:
    wr = csv.writer(dest, lineterminator="\n")
    wr.writerow(["problema","declaracion_lean","categoria_fc","firma","trabajo","nota",
                 "pr_de_este_proyecto","pr_externa","fuente_fc","estado_ficha_por_numero",
                 "fecha_ficha","enlace_formal_por_numero","problema_original"])
    wr.writerows(out)
for col in (2,3,4):
    print(Counter(r[col] for r in out))
print("Rows with notes", sum(bool(r[5]) for r in out))
print("Numbers with notes", len({r[0] for r in out if r[5]}))
print("PRs", sorted({r[6] for r in out if r[6]}))
