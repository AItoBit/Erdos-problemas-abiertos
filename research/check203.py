"""Reconstruct simultaneous covering congruences for the two axes of Erdős 203."""
from math import gcd,lcm

if not __debug__:
    raise RuntimeError("Enable assertions for the certificate checks")

# p followed by the residue that 2^k 3^l must hit to get divisibility by p.
pairs = [(7,4),(5,3),(31,2),(17,15),(11,3),(13,1),(151,128),(257,255),
         (41,40),(241,225),(331,16),(61681,61680),(97,2),(673,161),
         (61,41),(1321,1188),(73,70),(4561,2000),(1181,938),(6481,6472),
         (271,90),(42521761,41990320),(47763361,14149920),(298801,9),(26050081,18588735)]
m,M=1,6
for p,v in pairs:
    assert gcd(M,p)==1
    m += M * ((-pow(v,-1,p)-m)*pow(M,-1,p) % p)
    M *= p
assert gcd(m,6)==1 and 1<m<M and all(1<p<m and (m*v+1)%p==0 for p,v in pairs)
print("m",m)
print("M",M)
for a,n in [(2,240),(3,120)]:
    choices = []
    for r in range(n):
        p = min(p for p,v in pairs if pow(a,n,p)==1 and pow(a,r,p)==v)
        assert M%p==0 and (m*a**r+1)%p==0
        choices.append(p)
    other=5-a
    period = lcm(*(p-1 for p in set(choices)))
    assert all(pow(other,period,p)==1 for p in set(choices))
    print("base",a,"period",n,"other base",other,"other exponent multiple",period)
    print("divisors",*choices)
# First location missed by all these divisors. This is not a primality test.
for k in range(1,100):
    misses = [j for j in range(1,100) if all((pow(2,k,p)*pow(3,j,p))%p!=v for p,v in pairs)]
    if misses:
        print("uncovered by these divisors",k,misses[0])
        break

# Extend without disturbing either original cover. Each new modulus removes
# at least one uncovered pair. Reuse that residue as often as possible.
from collections import Counter
seed,step=m,M
side=64
todo=[(k,l) for k in range(1,side+1) for l in range(1,side+1)
      if all(pow(2,k,p)*pow(3,l,p)%p!=v for p,v in pairs)]
print("initial uncovered in square",len(todo))
new=[]
p=3
while todo:
    p+=2
    if gcd(p,M)>1:
        continue
    values=[pow(2,k,p)*pow(3,l,p)%p for k,l in todo]
    v=Counter(values).most_common(1)[0][0]
    m+=M*((-pow(v,-1,p)-m)*pow(M,-1,p)%p)
    M*=p
    new.append((p,v))
    todo=[z for z,w in zip(todo,values) if w!=v]
assert m%step==seed and M%step==0 and gcd(6,m)==1
assert all(1<p<m and M%p==0 and (m*v+1)%p==0 for p,v in pairs+new)
# Fresh direct check on all 4,225 cells, including the two axes.
for k in range(side+1):
    for l in range(side+1):
        x=(m<<k)*3**l+1
        assert any(x%p==0 for p,_ in pairs+new)
print("square",side,"extra moduli",len(new),"largest",p)
print("moduli and target residues",new)
print("extended m",m)
print("extended M",M)
