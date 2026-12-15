"""Reproduce the 15 December comparison. Run from the repository root with PyYAML."""
import argparse
import csv
import hashlib
import json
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

round4 = json.loads(Path("research/round4.json").read_text(encoding="utf-8"))
assert len(round4) == 50 and set(round4) == {
    r["declaracion_lean"] for r in rows if 263 <= int(r["problema"]) <= 326
}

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
    if n in (39,40,41,44):
        summary, note = "parcial", "39-44"
    if n in (49,50,51,52):
        summary, note = "parcial", "49-52"
        if n == 49:
            summary = "todos los prefijos hasta 100 millones"
        if n == 51:
            summary = "preimagen mínima certificada para dos valores"
    if n in (59,60,61,64,65):
        summary, note = "parcial", "59-65"
        if n == 59 and name.endswith(".c4"):
            summary, submitted = "cota inferior Lean y prepublicación externa", PR+"10570"
        if n == 60:
            summary, other = "refutación externa reproducida en Lean", PR+"9348"
        if n == 65:
            summary, submitted = "subcasos y referencia para parte menor grande", PR+"10571"
    if n in (66,68,70,74,75,77,78,80):
        summary, note = "parcial", "66-80"
        if n == 66:
            summary, submitted = "prueba externa reproducida en Lean, PR para límite uno", PR+"10574"
        if n == 68:
            summary = "denominadores hasta 10^10000 excluidos"
        if n == 70 and name.endswith(".omega_one"):
            summary, other = "refutación externa reproducida en Lean", PR+"7296"
        if n == 74:
            summary, submitted = "refutación externa reproducida en Lean", PR+"10572"
        if n == 75:
            summary = "resultado condicional"
    if n in (81,82,85,86,87,89,91,94,96,98,99,100):
        summary, note = "parcial", "81-100"
        if n == 81:
            summary, other = "manuscrito externo, formalización condicional", PR+"8215"
        if n == 96:
            summary, other = "refutación externa reproducida en Lean", PR+"8219"
    if n in (101,102,103,104,107,114):
        summary, note = "parcial", "101-114"
        if n == 101 or (n == 102 and name.endswith(".five")):
            summary = "equivalencia de 101 y 102.five"
        if n == 114:
            summary, submitted = "prueba Lean externa de Zhang", PR+"10573"
    if n in (120,123,124,125,126,128,133,137):
        summary, note = "parcial", "120-137"
        if n == 123:
            summary, other = "prueba externa reproducida en Lean", PR+"7427"
        if n == 124:
            summary, note = "familias certificadas, faltan los cuantificadores generales", "124"
        if n == 125:
            summary = "reducción a una pregunta de densidad superior"
        if n == 137:
            summary = "finitud de los pares candidatos en Lean"
            if name.endswith(".multiple_powerful_factors"):
                summary, other = "prueba externa reproducida en Lean", PR+"10476"
    if n in (138,141,142,145,147,148) and not (n == 142 and name.endswith(".lower")):
        note = "138-148"
        summary = {138: "subsucesión de cocientes grandes",
                   141: "equivalencia y criba hasta 10^9",
                   142: "orden logarítmico y exclusión de escalas",
                   145: "criterio equivalente de colas uniformes",
                   147: "casos impares con pérdida explícita",
                   148: "recurrencia inferior y comparación de escalas"}[n]
    if n == 148:
        submitted = PR+"10575"
    if n in (151,153,155,158,159,160,161,162,165,168,170):
        note = "151-170"
        summary = {151: "parcial, condiciones sobre grados y triángulos",
                   153: "criterio suficiente en escalas diádicas",
                   155: "k = 2 en Lean y densidad cero de excepciones para k fijo",
                   158: "traslaciones de un mismo conjunto de Sidon",
                   159: "cota cuadrática, falta ahorrar una potencia",
                   160: "comparación asintótica",
                   161: "reducción al extremo cero para triples",
                   162: "equivalencia para el parámetro cero",
                   165: "equivalencia por inversión con el 151",
                   168: "intervalo racional y restricción del denominador",
                   170: "mínimos exactos de 0 a 30"}[n]
        if n == 160:
            if name.endswith(".better_upper"):
                summary, other = "prueba externa reproducida en Lean", PR+"9325"
            else:
                summary, other = "deducción escrita de Bloom y Sisask", PR+"8284"
        if n == 168:
            note = "168"
            if name.endswith(".i"):
                summary, submitted = "fórmula externa y acotación independiente", PR+"10576"
    if n == 155:
        submitted = PR+"10578"
    if n == 174:
        note = "174"
        if name.endswith(".graham"):
            summary, other = "refutación externa reproducida en Lean", PR+"7706"
        else:
            submitted = PR+"10580"
            summary = ("refutación de Leader–Russell–Walters en Lean"
                       if name.endswith(".leader_russell_walters") else
                       "clasificación transferida a conjuntos en Lean")
    if n in (188,195,197,200,203,205,208,211,212,213):
        note = "188-213"
        summary = {188: "equivalencia por compacidad para cada longitud",
                   195: "infinitas ternas con ancla fijada",
                   197: "condición necesaria en cada parte de la partición",
                   200: "inversión y cota logarítmica",
                   203: "dos familias infinitas y certificado hasta 64 en ambos exponentes",
                   205: "2038 excepciones impares hasta 10^8",
                   208: "implicaciones entre cotas y criba hasta 10^8",
                   211: "cota de un sexto en dos rangos de colinealidad",
                   212: "implicación de 212 a 213",
                   213: "deducción condicional a partir de 212"}[n]
    if n in (217,218,233,234,236,238):
        note = "217-238"
        summary = {217: "ejemplos de 1 a 8 y exclusión acotada para 9 en dos retículos",
                   218: "densidad cero de empates y equivalencia de ambas desigualdades",
                   233: "reducción al control de huecos largos",
                   234: "basta la existencia en los racionales no negativos",
                   236: "cota en un conjunto de densidad uno y en todos los pares",
                   238: "todo c₁ para c₂ menor que 2, c₁ pequeño en general"}[n]
        if n == 218 and name.endswith(".infinite_equal_prime_gap"):
            summary = "equivalencia con 141 para ternas y recuento finito"
    if n in (241,242,243,244,247,249,251,257):
        note = "241-257"
        summary = {241: "máximos exactos de orden 3 hasta N = 100",
                   242: "23 clases de residuos módulo 24 en Lean",
                   243: "criterio suficiente de producto acotado",
                   244: "raíces de enteros y perturbaciones acotadas",
                   247: "irracionalidad y trascendencia bajo separación adicional",
                   249: "denominadores hasta 10^10000 excluidos",
                   251: "denominadores hasta 10^10000 excluidos",
                   257: "criterio por mínimo común múltiplo y cadenas de divisibilidad"}[n]
        if n == 241 and name.endswith(".generalization"):
            summary = "máximos exactos de órdenes 4 a 6 hasta N = 120"
        if n == 242:
            if name.endswith(".schinzel_generalization"):
                summary = "numeradores 1 a 3 en Lean y familias con numerador variable"
            else:
                other = PR+"8774"
    if n == 261:
        note = "261"
        summary = ("descomposiciones finitas para 1 ≤ n ≤ 1000000"
                   if name.endswith(".ii") else "al menos 32768 representaciones infinitas de 1")
    if name in round4:
        summary, note, own, prior = round4[name]
        submitted = PR + str(own) if own else ""
        other = PR + str(prior) if prior else other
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
