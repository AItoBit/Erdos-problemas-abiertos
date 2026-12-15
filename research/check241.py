"""Compute exact small B_r extrema by enumerating sets in increasing order."""
from itertools import combinations_with_replacement
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertion checking")
def search(N,r):
    # Bits for all sums with 0 through r terms, including repetitions.
    smallest={1:(0,)}
    visited=0
    def visit(A,old):
        nonlocal visited
        visited+=1
        for x in range(A[-1]+1,N):
            nxt=[1]
            for j in range(1,r+1):
                extra=nxt[-1]<<x
                if old[j]&extra:
                    break
                nxt.append(old[j]|extra)
            else:
                B=A+(x,)
                if len(B) not in smallest or x<smallest[len(B)][-1]:
                    smallest[len(B)]=B
                visit(B,nxt)
    visit((0,),[1]*(r+1))
    print("order",r,"max N",N,"normalized sets",visited)
    for k,A in sorted(smallest.items()):
        assert len({sum(v) for v in combinations_with_replacement(A,r)})==comb(k+r-1,r)
        print("size",k,"first N",A[-1]+1,"witness",*(a+1 for a in A))

for r,N in [(3,100),(4,120),(5,120),(6,120)]:
    search(N,r)
