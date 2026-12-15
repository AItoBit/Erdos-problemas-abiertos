"""Exact dyadic sieve for Erdős problem 1142. Python 3.9+, no external packages.

For a solution in [2^m,2^(m+1)), m>=11, n-2^k must avoid all prime
divisors <=997 for 1<=k<m. All such differences exceed 997.
An uncovered case always triggers a failure before any final conclusion.
"""
from math import isqrt, prod
import sys

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

PRIMES = [q for q in range(3, 998, 2) if prime(q)]
CHUNK = 1 << 18

def admissible(n):
    return n > 2 and all(prime(n - 2**k) for k in range(1, n.bit_length())
                         if 2**k < n)

def search(m):
    if m < 11:
        raise ValueError("Dyadic sieve requires m >= 11")
    lo, hi = 1 << m, 2 << m
    powers = {q: {pow(2, k, q) for k in range(1, m)} for q in PRIMES}
    M = prod(q for q in PRIMES if len(powers[q]) == q - 1)
    # n is odd, since n-2 is prime and exceeds two. Parameterize it by
    # n = start + step*j, 0 <= j < length, with M | n and n odd.
    step = 2 * M
    start = lo + ((M - lo) % step)
    length = max(0, (hi - start + step - 1) // step)
    constraints = []
    for q in PRIMES:
        if M % q:
            good = [j for j in range(q) if (start + step*j) % q not in powers[q]]
            constraints.append((q, good))
    # Order matters only for speed. All cutoff decisions use integers.
    constraints.sort(key=lambda t: len(t[1]) / t[0])
    # Compute allowed residues r (mod Q) using the most restrictive primes.
    Q, residues = 1, [0]
    while length > Q * CHUNK and constraints:
        q, good = constraints[0]
        if len(residues) * len(good) > 400000:
            break
        constraints.pop(0)
        inv = pow(Q, -1, q)
        residues = [r + Q * ((v-r)*inv % q) for r in residues for v in good]
        Q *= q
    # j = r + Q*t. For each remaining q the mask of allowed t when r=0
    # is periodic with period q. Offset it by r/Q (mod q) for general r.
    width = min(CHUNK, (length + Q - 1) // Q)
    masks = []
    for q, good in constraints:
        inv = pow(Q, -1, q)
        pattern = sum(1 << (v * inv % q) for v in good)
        period = q
        while period < width + q:
            pattern |= pattern << period
            period *= 2
        masks.append((q, inv, pattern))
    survivors = []
    for r in residues:
        count = (length - r + Q - 1) // Q
        for offset in range(0, count, CHUNK):
            bits = (1 << min(CHUNK, count - offset)) - 1
            for q, inv, pattern in masks:
                bits &= pattern >> ((r*inv + offset) % q)
                if not bits:
                    break
            while bits:
                lowbit = bits & (-bits)
                t = offset + lowbit.bit_length() - 1
                survivors.append(start + step * (r + Q*t))
                bits ^= lowbit
    return length, sorted(survivors)

def main(limit):
    if limit < 12:
        raise ValueError("Use an integer at least 12")
    small = [n for n in range(3, 2**11) if admissible(n)]
    if small != [4, 7, 15, 21, 45, 75, 105]:
        raise ArithmeticError(small)
    total = 0
    for m in range(11, limit):
        length, survivors = search(m)
        total += length
        print(f"m={m:3}  odd multiples={length:17}  survivors={len(survivors)}", flush=True)
        for n in survivors:
            if n > 2**36 or admissible(n):
                raise ArithmeticError(f"Unresolved candidate {n} in slab m={m}")
    print(f"Reduced multipliers covered: {total}")
    print(f"Solutions for 2 < n < 2^{limit}: {small}")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 90)
