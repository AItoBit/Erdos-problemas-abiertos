"""Reproduce the exact finite base of the estimate in 409.md using only integers."""
from math import gcd


def next_term(n):
    return 1 + sum(gcd(n, k) == 1 for k in range(1, n + 1))


def base_times():
    steps = {1: 1}
    for n in range(2, 64):
        t = next_term(n)
        assert 2 <= t <= n
        prime = all(n % d for d in range(2, n))
        assert prime == (t == n)
        steps[n] = 0 if prime else 1 + steps[t]
    return steps


if __name__ == "__main__":
    times = base_times()
    assert all(f * f <= n for n, f in times.items())
    assert max(times.values()) == 3
    for value in (2, 3):
        print(value, [n for n, f in times.items() if f == value])
