"""Farey exclusions for the two binary series. The prime series is zero based."""
from check68 import neighbors
from hashlib import sha256
import json

if not __debug__:
    raise RuntimeError("Enable assertion checking")
N = 70000
B = 10**10000
M = 1 << N
phi = list(range(N+1))
for p in range(2,N+1):
    if phi[p]==p:
        for i in range(p,N+1,p):
            phi[i] -= phi[i]//p
limit=1000000
sieve=bytearray([1])*(limit+1)
sieve[:2]=bytes(2)
for p in range(2,1001):
    if sieve[p]:
        sieve[p*p::p]=bytes((limit-p*p)//p+1)
primes=[i for i in range(limit+1) if sieve[i]]
assert len(primes)>N and primes[:4]==[2,3,5,7]
assert all((phi[i]==i-1)==bool(sieve[i]) for i in range(2,N+1))

def check(tag,values,tail):
    S=0
    for v in values:
        S=2*S+v
    a,b,c,d=neighbors(S,M,B)
    assert 0<b<=B and 0<d<=B and b*c-a*d==1 and b+d>B
    assert a*M<S*b and (S+tail)*d<c*M
    digest=sha256('|'.join(format(t,'x') for t in (a,b,c,d)).encode('ascii')).hexdigest()
    print(json.dumps(dict(problem=tag,last_index=N,last_value=values[-1],
         tail_in_units=tail,scale_power_two=N,excluded_through_power_ten=10000,
         unimodular=True,strict_enclosure=True,sha256_abcd=digest),sort_keys=True))

check(249,phi,N+2)
check(251,primes[:N+1],N*N+4*N+6)
