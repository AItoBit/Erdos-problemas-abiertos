"""Exact check of the seven-prime distortion estimate in 7.md. Python 3.9+."""

from fractions import Fraction as F
from math import prod

# Each tuple gives (reference prime p, clipping parameter k).
STAGES = [(3, 1), (5, 1), (7, 2), (11, 4), (13, 6), (17, 8), (19, 10)]


def excess(stages, k, scale=1):
    """E[(scale * product(1 + T_i) - k)_+] with independent T_i."""
    # Keep only states below k. Recover the full right tail from its first moment.
    mean = F(scale)
    small = {scale: F(1)} if scale < k else {}
    for p, h in stages:
        r = F(p - 1, p - 1 - h)
        mean *= 1 + r / (p - 1)
        nxt = {}
        for x, mass in small.items():
            tail = F(1)
            for t in range((k - 1) // x):
                new_tail = r / p ** (t + 1)
                y = x * (1 + t)
                nxt[y] = nxt.get(y, F(0)) + mass * (tail - new_tail)
                tail = new_tail
        small = nxt
    return mean - k + sum(mass * (k - x) for x, mass in small.items())


def certificate(stages):
    assert stages[:2] == [(3, 1), (5, 1)]
    assert all(1 <= k <= p - 2 for p, k in stages)
    basic, slope, saving = F(1, 3), F(1), F(0)
    for i, (p, k) in enumerate(stages[2:], 2):
        denom = p - 1 - k
        b = excess(stages[:i], k) / denom
        h1 = excess(stages[2:i], k) / denom
        h2 = excess(stages[2:i], k, 2) / denom
        assert 0 <= h1 <= h2
        basic += b
        slope -= h2
        saving += h1 / 3 + (h2 - h1) / 9
        print(f"p={p:2}, b={b}, h(1)={h1}, h(2)={h2}")
    # Thus the maximum of the affine upper bound occurs at ell = 1/3.
    assert slope > F(93,100)
    return basic, slope, basic - saving


def initial_check():
    basic, slope, bound = certificate(STAGES)
    print("uncorrected =", basic, float(basic))
    print("slope       =", slope, float(slope))
    print("corrected   =", bound, float(bound))
    print("retained   >=", 1 - bound, float(1 - bound))
    assert F(1) < basic
    assert bound < F(993895, 10**6)
    assert excess(STAGES,12) / 10 > F(9,100)
    return bound

def tail():
    from math import isqrt
    # T_i variables defined by P(T_i >= a) = (p_i-1)/(p_i-1-k_i) p_i^(-a).
    third = prod(1 + (7 + F(12,p-1) + F(6,(p-1)**2)) / (p-1-k)
                 for p, k in STAGES)
    print("third moment =", third, float(third))
    assert third < 4900
    N = 10**6
    # Analytic remainder for t=p-1 >= N.
    analytic = 11 * F(1001,1000) * (F(48,N) + F(8,35)/(2-F(81,10)*F(8,35))) / N**2
    print("analytic bound per unit of moment =", analytic, float(analytic))
    assert analytic < F(18,N**2)
    s = bytearray([1]) * (N + 1)
    for p in range(2, isqrt(N) + 1):
        if s[p]:
            s[p*p::p] = bytes(len(s[p*p::p]))
    # V bounds the future loss per unit of third moment. Round upwards.
    scale = 10**25
    v = 18 * scale // N**2
    for p in range(N, 600, -1):
        if s[p]:
            t = p - 1
            den = 2 * t**3
            num = 4 * scale + (den + 21*t*t + 36*t + 18) * v
            v = (num + den - 1) // den
    return F(4900 * v, scale)


if __name__ == "__main__":
    bound = initial_check()
    extra = tail()
    print("additional loss <=", extra, float(extra))
    assert extra < F(5997, 10**6)
    assert bound + extra < 1
