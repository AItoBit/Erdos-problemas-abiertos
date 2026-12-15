"""Use positive Taylor terms and a geometric tail to bound exp(exp(i))."""
from fractions import Fraction as Q

def exp_bounds(x,n):
    assert 0 < x < n
    term = total = Q(1)
    for k in range(1,n+1):
        term *= x/k
        total += term
    first = term*x/(n+1)
    return total, total + first / (1-x/(n+2))

if not __debug__:
    raise RuntimeError("Enable assertion checking")
for i,integer in enumerate([2,15,1618,528491311]):
    if i == 0:
        l,u=Q(1),Q(1)
    else:
        l,u=exp_bounds(Q(i),40)
    assert integer < exp_bounds(l,110)[0] < exp_bounds(u,110)[1] < integer+1
    print(i,integer)
