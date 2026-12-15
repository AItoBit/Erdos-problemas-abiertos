"""Enumerate restricted difference bases by increasing size. Both endpoints are forced."""
from itertools import combinations

def ruler(n):
    if n == 0:
        return (0,)
    full = (1 << (n+1)) - 1
    for m in range(2,n+2):
        if m*(m-1) < 2*n:
            continue
        for inside in combinations(range(1,n),m-2):
            if inside and inside[0] > n-inside[-1]:
                continue  # reflection is also a ruler
            marks = (0,*inside,n)
            bits = sum(1 << x for x in marks)
            diffs = bits
            for x in inside:
                diffs |= bits >> x
            if diffs == full:
                assert set(range(n+1)) == {a-b for a in marks for b in marks if a>=b}
                return marks
    raise AssertionError(n)

if not __debug__:
    raise RuntimeError("Enable assertion checking")
for n in range(31):
    result = ruler(n)
    print(n,len(result),*result)
