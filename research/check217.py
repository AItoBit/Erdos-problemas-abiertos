"""Independently read the Lean witness coordinates and test minors by expansion."""
import ast
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

def det(rows):
    if not rows:
        return 1
    return sum((-1)**i * v * det([r[:i]+r[i+1:] for r in rows[1:]])
               for i,v in enumerate(rows[0]))

if not __debug__:
    raise RuntimeError("Enable assertion checking")
src = Path("ErdosResearch/Crescent.lean").read_text()
cases = re.findall(r"theorem certificate\d+ : check (\d+) (\d+)\s+(\[.*?\]) = true", src)
assert [int(n) for n,_,_ in cases] == list(range(1,9))
for num, metric, coords in cases:
    n,g = int(num), int(metric)
    def sq(x,y):
        return x*x+g*x*y+y*y
    pts=ast.literal_eval(coords)
    assert len(pts)==n==len(set(pts)) and g in [0,1]
    rows = [[1,x,y,sq(x,y)] for x,y in pts]
    for k in (3,4):
        assert all(det([r[:k] for r in subset]) for subset in combinations(rows,k))
    ds=Counter(sq(x-u,y-v) for (x,y),(u,v) in combinations(pts,2))
    assert sorted(ds.values()) == list(range(1,n))
    print("n",n,"metric",g,"squared lengths by multiplicity",*sorted(ds,key=ds.get))
