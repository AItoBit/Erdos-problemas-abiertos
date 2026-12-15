"""Exact interval certificates for sums of powers in Erdos 124."""
from fractions import Fraction
from itertools import combinations
from math import gcd


def proof(D, k, limit=5000000):
    """Return conductor, prefix total, next power and number of columns."""
    assert min(D) >= 3 and gcd(*D) == 1 and k > 0
    sigma = sum(Fraction(1, d-1) for d in D)
    assert sigma > 1
    cost = sum(Fraction(d**k, d-1) for d in D)
    powers = [d**k for d in D]
    bits, total, count = 1, 0, 0
    while total <= limit:
        x = min(powers)
        # Test for a long central interval by complement symmetry.
        if total + 1 >= x:
            stop = total // 2 + 1
            conductor = ((~bits) & ((1 << stop) - 1)).bit_length()
            capacity, rest = total + 1 - 2*conductor, list(powers)
            while capacity >= min(rest) and (sigma-1)*min(rest) < cost + 2*conductor - 1:
                y = min(rest)
                t = rest.index(y)
                rest[t] *= D[t]
                capacity += y
            if conductor <= x and capacity >= min(rest):
                assert ((bits >> conductor) & ((1 << (total+1-2*conductor))-1)
                        == (1 << (total+1-2*conductor))-1)
                assert conductor == 0 or (conductor <= x and not ((bits >> (conductor-1)) & 1))
                return (conductor, total, x, count)
        i = powers.index(x)
        bits |= bits << x
        total += x
        count += 1
        powers[i] *= D[i]
    return None


def evaluate(k, largest=15, limit=16000000):
    """Check all eligible sets in a box; skip supersets only after a proof."""
    pool = range(3, largest+1)
    proven, failed, boundary = {}, [], []
    total = 0
    for size in range(3, len(pool)+1):
        for D in combinations(pool, size):
            if gcd(*D) != 1:
                continue
            sigma = sum(Fraction(1, d-1) for d in D)
            if sigma == 1:
                boundary.append(D)
            if sigma <= 1:
                continue
            total += 1
            if any(set(E).issubset(D) for E in proven):
                continue
            answer = proof(D, k, limit)
            if answer is None:
                failed.append(D)
            else:
                proven[D] = answer
    print("k", k, "largest", largest, "sigma > 1", total, "proved", total - len(failed),
          "direct", len(proven), "unresolved", len(failed))
    print("boundary (excluded)", boundary)
    print("unresolved under the cap", failed)
    print("maximum threshold among certificates", max((r[0], D) for D, r in proven.items()))
    for D, data in proven.items():
        print(k, ",".join(map(str, D)), *data)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the certificate checks")
    for start in range(1, 4):
        evaluate(start)
