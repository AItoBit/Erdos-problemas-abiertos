"""Enumerate cluster primes by growing the exact bitset of prime differences."""
from math import isqrt

LIMIT = 1_000_000
isprime = bytearray([1]) * (LIMIT+1)
isprime[:2] = b'\x00\x00'
for p in range(2, isqrt(LIMIT)+1):
    if isprime[p]:
        isprime[p*p::p] = bytes(len(isprime[p*p::p]))
primes = [n for n, ok in enumerate(isprime) if ok]
diff = recent = prev = required = 0
clusters = []
for p in primes:
    recent = (recent << (p-prev)) | 1
    diff |= recent
    if p >= 5:
        required = (1 << (p-1)) // 3
    passed = (diff & required) == required
    if p < 500:
        assert passed == all(any(isprime[a-d] for a in range(d+2,p+1) if isprime[a])
                             for d in range(0,p-2,2))
    if passed:
        clusters.append(p)
    prev = p
print('Prime cutoff', LIMIT, 'primes examined',len(primes))
print('Count',len(clusters),'last ten',clusters[-10:])
print('First failure',next(p for p in primes if p not in clusters))
