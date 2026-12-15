"""Cross-reference manually reviewed target correspondences and saved Lean logs.

This script checks the inventory and the recorded dependencies. Comparing the
mathematical content of a proof with the archive remains a separate review.
"""
from pathlib import Path
import csv
import re
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Enable assertion checking")
with open("seguimiento.csv",encoding="utf-8") as f:
    archive = {row["declaracion_lean"]:row for row in csv.DictReader(f)}
assert len(archive)==813
targets = {}
def target(num,suffix,kind,proof):
    name=f"Erdos{num}.erdos_{num}{suffix}"
    assert name in archive and archive[name]["nota"] and proof not in targets
    targets[proof]=(name,kind)
for letter in "abc":
    target(18,letter,"afirmativa","Archive18.erdos_18"+letter)
target(60,"","negativa","Archive60.refutation")
target(66,"","afirmativa","Archive66.nonzero_limit")
target(70,".variants.omega_one","negativa","Archive70.refutation")
target(74,".variants.sqrt","negativa","Archive74.refutation")
target(96,"","negativa","Archive96.refutation")
if Path("verification/lean114.txt").is_file():
    target(114,"","afirmativa","Archive114.erdos_114")
target(123,".variants.powers_2_3_5_snug","afirmativa","Archive123.snug")
target(137,".variants.multiple_powerful_factors","afirmativa","Archive137.multiple_powerful_factors")
target(160,".better_upper","cota explícita","Archive160.better_upper")
target(174,"","clasificación","Archive174Main.classification")
target(174,".variants.graham","negativa","Archive174.refutation")
target(174,".variants.leader_russell_walters","negativa","Archive174LRW.refutation")
target(269,".variants.rational","negativa","Archive269.refutation")
target(282,".variants.graham","negativa","Archive282.refutation")
target(308,".variants.all_N","afirmativa","Archive308.all_N")
for suffix,kind in [("","búsqueda acotada"),(".isBigO","cota explícita"),(".isLittleO","cota explícita")]:
    target(409,".parts.i"+suffix,kind,"Erdos409.erdos_409.parts.i"+suffix)
target(422,".variants.growth_rate","cota para toda solución total","Erdos422.erdos_422.variants.growth_rate")
target(786,".parts.i","negativa","Erdos786.not_erdos_786_parts_i")
assert len({n for n,k in targets.values()})==len(targets)

results={}
for log in sorted(Path("verification").glob("lean*.txt")):
    sub=log.stem[4:]
    text=log.read_text()
    url=re.search(r"Selected lines from (https://[^\s]+)",text)[1]
    revision=re.search(r"Commit ([0-9a-f]{40})",text)[1]
    if not sub:
        subprocess.run([sys.executable,"scripts/check_lean.py",str(log)],check=True)
        sources=sorted(Path("ErdosResearch").glob("*.lean"))
    else:
        sources=[Path("bridges")/sub/"Proof.lean"]
        if sub=="174main":
            sources.append(Path("bridges/174main/Adapter.lean"))
    names=set()
    for source in sources:
        lean=source.read_text()
        ns, = re.findall(r"^namespace (\S+)$",lean,re.M)
        if sub:
            with tempfile.TemporaryDirectory() as work:
                part=Path(work)/"part.log"
                part.write_text("\n".join(l for l in text.splitlines() if l.startswith("'"+ns+".")))
                subprocess.run([sys.executable,"scripts/check_bridge.py",str(source),str(part)],check=True)
        for match in re.finditer(r"^(?:theorem|lemma) (\S+)",lean,re.M):
            decl=ns+"."+match[1]
            assert decl not in results
            line=lean.count("\n",0,match.start())+1
            link=f"https://github.com/AItoBit/Erdos-problemas-abiertos/blob/{revision}/{source}#L{line}"
            deps, = re.findall("'"+re.escape(decl)+r"' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)",text)
            names.add(decl)
            results[decl]=[*targets.get(decl,("","")),decl,link,str(log),url,deps]
    assert names==set(re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",text))
assert targets.keys() <= results.keys()
with open("verification/resultados.csv","w",encoding="utf-8",newline="") as out:
    w=csv.writer(out,lineterminator="\n")
    w.writerow(["enunciado_del_indice","respuesta","resultado_lean","codigo_verificado","registro","ejecucion","dependencias"])
    w.writerows(results[key] for key in targets)
    w.writerows(results[key] for key in sorted(results.keys()-targets.keys()))
print(f"{len(results)} named results. {len(targets)} mapped to distinct archive declarations.")
