"""Audit the integer sweep, initial components and rational enclosure for Erdős 168."""
from fractions import Fraction as Q
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertion checking")
rows = [tuple(map(int, row.split())) for row in Path("verification/check168.txt").read_text().splitlines()]
limit = 3**26
smooth = sorted(m for a in range(limit.bit_length()) for b in range(26)
                if (m := 2**a * 3**b) < limit)
assert [r[0] for r in rows] == smooth
s = total = Q()
previous = 0
for i, (m, size, best, cover, delta) in enumerate(rows,1):
    assert i == size == best + cover
    assert delta == best - previous and delta in (0,1)
    if i <= 16:
        # Use the original forbidden triples, independently of column states.
        base = smooth[:i]
        triples = [sum(1 << base.index(d*x) for d in (1,2,3)) for x in base if 3*x <= m]
        assert best == max(mask.bit_count() for mask in range(1<<i)
                           if all(mask & t != t for t in triples))
    if m == 1296:
        assert cover == 13
    if m == 1536:
        assert cover == 14
    s += Q(delta,3*m)
    total += Q(1,3*m)
    previous = best
lo, hi = s, s + 1 - total
assert Q(800965755003,10**12) < lo <= hi < Q(800965755009,10**12)
a,b,c,d = 205849,257001,95709,119492
assert Q(a,b) < lo <= hi < Q(c,d)
assert b*c-a*d == 1
assert lo <= Q(a+c,b+d) <= hi
print("smooth numbers below", limit, len(rows))
print("lower",lo)
print("upper",hi)
print("width",hi-lo)
print("0.800965755003 < rho < 0.800965755009")
print("smallest possible denominator in this interval",b+d)
print("mediant",Q(a+c,b+d))
