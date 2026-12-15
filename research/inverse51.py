"""Rigorous minimum-preimage certificate for Erdős #51. Python 3.10+.

Every actual prime passes 'possible_prime'. Composite survivors can only
enlarge the recursion's search space, lowering its proposed lower bound.
The upper bound is checked separately by exact trial division.
"""
from functools import cache
from fractions import Fraction
from math import isqrt, prod

OLD = (3, 5, 17, 47, 347, 1187, 1367, 5387)
WITNESS = OLD + (12_658_967,)
FACTOR_BASE = (2, 23, 173, 593, 683, 2693, 6_329_483)


def prime_by_division(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


@cache
def possible_prime(n):
    # Fermat's little theorem is used only to EXCLUDE candidates.
    for b in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
        if b < n and pow(b, n - 1, n) != 1:
            return False
    return n >= 2


@cache
def divisors(n):
    result = [1]
    for p in FACTOR_BASE:
        current = list(result)
        power = 1
        while n % p == 0:
            power *= p
            n //= p
            result.extend(d*power for d in current)
    if n != 1:
        raise ArithmeticError("Incomplete factor base")
    return sorted(result)


@cache
def lower(n, after=1):
    """Lower bound for an inverse whose primes are all strictly above after."""
    if n == 1:
        return 1
    if n % 2:
        return None  # Euler's totient is even beyond 2.
    best = None
    for d in divisors(n):
        p = d + 1
        if p <= after or not possible_prime(p):
            continue
        remaining, power = n // d, p
        while True:
            tail = lower(remaining, p)
            if tail is not None:
                candidate = power * tail
                if best is None or candidate < best:
                    best = candidate
            if remaining % p:
                break
            remaining //= p
            power *= p
    return best


if __name__ == "__main__":
    if not all(map(prime_by_division, WITNESS + FACTOR_BASE)):
        raise ArithmeticError("A claimed prime is composite")
    if len(set(WITNESS)) != len(WITNESS):
        raise ArithmeticError("Repeated prime in witness")
    previous = None
    for primes in (OLD, WITNESS):
        a = prod(p-1 for p in primes)
        n = prod(primes)
        if lower(a) != n:
            raise ArithmeticError("Lower and upper bounds disagree")
        ratio = Fraction(n, a)
        if previous is not None and not previous < ratio:
            raise ArithmeticError("No strict improvement")
        previous = ratio
        print("totient", a, "minimum", n, "ratio", ratio, "approx", float(ratio))
