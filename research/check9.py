"""Finite local obstruction test for Erdős #9. Run with Python 3.10+.

For each period d through MAX_PERIOD and every assignment of one residue
to each odd prime p dividing 2**d-1, certify an exponent pair (i, i+h)
whose power sum differs from the assigned residue modulo every p.
The proof of the pruning rules is in the accompanying note.
"""
from functools import cache

MAX_PERIOD = 359
TRIAL_LIMIT = 150_000
SHIFT_COUNT = 8


def primes(bound):
    sieve = bytearray([1]) * (bound + 1)
    for p in range(2, bound + 1):
        if sieve[p]:
            yield p
            if p*p <= bound:
                sieve[p*p::p] = bytes((bound - p*p)//p + 1)


def inventory(limit, bound):
    groups = [[] for _ in range(limit + 1)]
    for p in primes(bound):
        if p == 2:
            continue
        x = 1
        for order in range(1, min(p, limit + 1)):
            x = 2*x % p
            if x == 1:
                groups[order].append(p)
                break

    # When d is reached, remainders[d] equals the cyclotomic value Phi_d(2).
    remainders = [(1 << d) - 1 for d in range(limit + 1)]
    for d in range(1, limit + 1):
        n = remainders[d]
        for j in range(2*d, limit + 1, d):
            if remainders[j] % n:
                raise ArithmeticError("Inexact cyclotomic division")
            remainders[j] //= n
        for p in groups[d]:
            if n % p:
                raise ArithmeticError("Missing prime of exact order")
            while n % p == 0:
                n //= p
        # Overestimate extra primes of exact order d by anonymous slots.
        while n > bound:
            n //= bound + 1
            groups[d].append(None)
    return groups


def certify(d, groups):
    items = [(o, p) for o in range(1, d + 1) if d % o == 0 for p in groups[o]]
    if sum(d//o for o, _ in items) < d:
        return 0  # The diagonal h = 0 suffices by the union bound.
    full = (1 << d) - 1
    classes = {o: [(full // ((1 << o) - 1)) << i for i in range(o)]
               for o, _ in items}

    @cache
    def masks(k):
        order, prime = items[k]
        if prime is None:
            raise RuntimeError(f"Unresolved anonymous slot for period {d}")
        rows = {}
        for h in range(SHIFT_COUNT):
            for i, mask in enumerate(classes[order]):
                residue = pow(2, i, prime) * (1 + pow(2, h, prime)) % prime
                rows.setdefault(residue, [0] * SHIFT_COUNT)[h] |= mask
        # Unattained residues remove no indices. They cannot improve a cover.
        return list(rows.values())

    visits = 0

    def search(uncovered, k):
        nonlocal visits
        visits += 1
        for h, available in enumerate(uncovered):
            left = available.bit_count()
            if left == 0:
                continue
            for order, _ in items[k:]:
                if order % 2 == 0 and h % order == order // 2:
                    break  # The coefficient 1 + 2**h can vanish on this line.
                left -= max((mask & available).bit_count() for mask in classes[order])
                if left <= 0:
                    break
            else:
                return  # Some index survives every completion of this branch.
        if k == len(items):
            raise RuntimeError(f"Candidate cover on tested lines for period {d}")
        for row in masks(k):
            search([a & ~b for a, b in zip(uncovered, row)], k + 1)

    search([full] * SHIFT_COUNT, 0)
    return visits


if __name__ == "__main__":
    groups = inventory(MAX_PERIOD, TRIAL_LIMIT)
    visits = [certify(d, groups) for d in range(1, MAX_PERIOD + 1)]
    print(f"Periods 1 through {MAX_PERIOD} certified, offsets 0 through {SHIFT_COUNT-1}.")
    print(f"Diagonal union bound alone sufficed for {visits.count(0)} periods.")
    print(f"Recursive nodes visited across remaining periods: {sum(visits)}.")
