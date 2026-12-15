"""Finite rational exclusion for Erdos 68. Run with Python 3.9 or later."""
from fractions import Fraction
from hashlib import sha256
import json


def enclose(m):
    n, factorial, lower = 1, 1, 0
    while factorial <= m:
        n += 1
        factorial *= n
        lower += m // (factorial - 1)
    # n! > m. Each of the n-1 truncated terms loses < 1 unit and
    # m times the remaining tail is at most m / (n * (n! - 1)) < 1.
    return n, lower, lower + n


def neighbors(t, m, bound):
    approx = Fraction(t, m).limit_denominator(bound)
    p, q = approx.numerator, approx.denominator
    if p * m <= t * q:
        d0 = (-pow(p, -1, q)) % q
        d = d0 + q * ((bound - d0) // q)
        return p, q, (p * d + 1) // q, d
    b0 = pow(p, -1, q)
    b = b0 + q * ((bound - b0) // q)
    return (p * b - 1) // q, b, p, q


def verify(m, bound, a, b, c, d):
    n, lower, upper = enclose(m)
    conditions = {
        'positive_denominators': 0 < b <= bound and 0 < d <= bound,
        'unimodular': b * c == a * d + 1,
        'strict_bracket': a * m < lower * b and upper * d < c * m,
        'denominator_gap': b + d > bound,
    }
    if not all(conditions.values()):
        raise ArithmeticError(conditions)
    # ASCII hexadecimal for reproducibility without decimal digit caps.
    data = '|'.join(format(t, 'x') for t in (a, b, c, d))
    return dict(last_factorial_index=n, numerator_width=upper - lower,
                checks=conditions, sha256_abcd=sha256(data.encode('ascii')).hexdigest())


def main():
    digits, precision = 10000, 20200
    bound, m = 10 ** digits, 10 ** precision
    _, lower, _ = enclose(m)
    result = verify(m, bound, *neighbors(lower, m, bound))
    result.update(excluded_denominators_through_power_of_ten=digits,
                  scale_power_of_ten=precision)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
