"""Cross-check the modular sieve against direct enumeration on small intervals."""

import unittest
from unittest.mock import patch
import check1142 as sieve


class DyadicSieveTest(unittest.TestCase):
    def test_mask_alignment(self):
        for m in (11, 12, 14):
            for primes in ([3, 5, 7], [7, 17, 23], [13, 19, 23, 31]):
                # Search *every* odd n in the slab. Do not use CRT or the
                # forced divisors in this reference computation.
                expected = [
                    n for n in range(2**m + 1, 2**(m+1), 2)
                    if all((n - 2**k) % q for q in primes for k in range(1, m))
                ]
                for chunk in (4, 33, 100000):
                    with self.subTest(m=m, primes=primes, chunk=chunk):
                        with patch.object(sieve, 'PRIMES', primes), patch.object(sieve, 'CHUNK', chunk):
                            self.assertEqual(sieve.search(m)[1], expected)

    def test_primality(self):
        self.assertTrue(all(sieve.admissible(n) for n in (4, 7, 15, 21, 45, 75, 105)))
        self.assertFalse(any(sieve.admissible(n) for n in (1, 2, 3, 106, 107)))


if __name__ == "__main__":
    unittest.main()
