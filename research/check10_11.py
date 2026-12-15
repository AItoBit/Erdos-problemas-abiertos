"""Finite tests for Erdős 10 and 11. Python 3.10+ and NumPy; no randomization."""
from fractions import Fraction
from math import factorial, isqrt
from itertools import combinations
import numpy as np

M = 2 ** 26
powers = [1 << i for i in range(26)]
mask = (1 << M) - 1
even = mask // 3
odd = mask ^ even
prime = np.ones(M, dtype=np.bool_)
prime[:2] = False
squarefree = np.ones(M, dtype=np.bool_)
squarefree[0] = False
for p in range(2, isqrt(M-1)+1):
    if prime[p]:
        prime[p*p::p] = False
        squarefree[p*p::p*p] = False


def pack(bits):
    return int.from_bytes(np.packbits(bits, bitorder='little'), 'little')


def add_power(bits, shifts):
    result = 0
    for s in shifts:
        result |= bits << s
    return result & mask


assert pack(prime) & ((1 << 10) - 1) == sum(1 << i for i in (2, 3, 5, 7))
reachable = pack(prime)
for k in range(5):
    missing = (mask ^ reachable) & ~3
    print('10', k, 'missing odd / even', (missing & odd).bit_count(), (missing & even).bit_count())
    if k == 3:
        assert not missing & odd
    if k < 4:
        reachable |= add_power(reachable, powers)
assert not missing

sq = pack(squarefree)
one = add_power(sq, powers)
two = add_power(one, powers)
not_four = mask ^ (mask // 15)
assert not (not_four & ~3 & ~one)
assert not (odd & ~3 & ~two)
print('11 all shifts, missing among nonmultiples of 4 for one power, odd for two powers', 0, 0)
single = [2, 4, 8, 16, 32, 64]
double = [4, 6, 8, 10, 12, 16, 18, 20, 32]
assert all(x in powers for x in single)
assert all(x in {a+b for a in powers if a > 1 for b in powers if b > 1} for x in double)
for shifts in (single, double):
    assert all((b-a) % (d*d) for a,b in combinations(shifts, 2) for d in range(3, isqrt(b-a)+1, 2))
    miss = odd & ~((1 << (max(shifts)+1))-1) & ~add_power(sq, shifts)
    print('11 fixed shifts', shifts, 'missing', miss.bit_count(), 'first', (miss & -miss).bit_length()-1 if miss else None)
    k = len(shifts)
    cap = 2000
    elementary = [Fraction(1)] + [Fraction(0)]*k
    for p in range(3, cap+1, 2):
        if prime[p]:
            for i in range(k, 0, -1):
                elementary[i] += elementary[i-1] / (p*p)
    upper = factorial(k)*sum(elementary[i]*Fraction(1,cap)**(k-i) / factorial(k-i) for i in range(k+1))
    bound = {6: Fraction(32, 10**8), 9: Fraction(65, 10**13)}[k]
    assert upper < bound
    print('relative upper density below', bound)

# Distinct binary positions suffice for at most k powers, by carrying equal powers.
large = 1117175146
small_primes = [int(q) for q in np.flatnonzero(prime[:isqrt(large)+1])]
positions = [1 << i for i in range(large.bit_length())]
for k in range(5):
    witness = None
    for terms in combinations(positions, k):
        a = large - sum(terms)
        if a >= 2 and all(a % q for q in small_primes if q*q <= a):
            witness = (a, terms)
            break
    if k <= 3:
        assert witness is None
    else:
        assert witness
        print('10 Grechuk witness, first prime and terms for k = 4', witness)
