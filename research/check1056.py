"""Reproduce the finite interval certificates for Erdős problem 1056, using integers only.

Source of witness data: https://primepuzzles.net/problems/prob_027.htm
For each prime p the tuple lists *half-open* interval boundaries.
"""
from math import isqrt


CERTIFICATES = (
    (11, (3, 5, 8)),
    (17, (2, 6, 12, 16)),
    (23, (2, 5, 9, 12, 22)),
    (71, (8, 10, 20, 52, 62, 64, 71)),
    (599, (29, 51, 123, 184, 251, 290, 501, 540, 556)),
    (3011, (2, 612, 724, 750, 806, 2206, 2262, 2288, 2400, 3010)),
    (27901, (2452, 2868, 4769, 10384, 18708, 19590, 19966, 22982, 24674,
             26323, 27264)),
    (52163, (2, 3925, 7292, 7428, 18520, 24932, 26082, 27232, 33644, 44736,
             44872, 52162)),
    (778699, (9081, 137132, 163150, 240820, 382405, 473720, 476286, 482828,
              486834, 565419, 592883, 624738, 730035)),
    (2374649, (653599, 689780, 789934, 845578, 869140, 946502, 950027, 1410795,
               1428148, 1505510, 1529072, 1584716, 1684870, 2374649)),
    (10428007, (816489, 1251082, 3384226, 4112651, 4237276, 4431560, 4467011,
                4835063, 7328695, 7385078, 7415727, 8460939, 8689397, 9295595,
                9661615)),
)


def product_mod(start, stop, modulus):
    product = 1
    for i in range(start, stop):
        product = product * i % modulus
    return product


def check(p, b):
    if p < 2 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        raise ValueError(f"{p} is not prime")
    if len(b) < 3 or b[0] < 2 or b[-1] > p:
        raise ValueError(f"Bad endpoints for {p}")
    for a, c in zip(b, b[1:]):
        if c < a + 2 or product_mod(a, c, p) != 1:
            raise ValueError(f"Invalid interval [{a}, {c}) modulo {p}")
    # Recompute factorials one step at a time, independently of the block products.
    value = 1
    residues = set()
    indices = {u - 1 for u in b}
    for i in range(1, b[-1]):
        value = value * i % p
        if i in indices:
            residues.add(value)
    if len(residues) != 1 or 0 in residues:
        raise ValueError(f"Factorials disagree modulo {p}")
    return value


if __name__ == "__main__":
    covered = set()
    for prime, boundaries in CERTIFICATES:
        residue = check(prime, boundaries)
        k = len(boundaries) - 1
        covered.update(range(2, k + 1))
        print(f"k={k:2}  p={prime:8}  common factorial residue={residue}")
    if covered != set(range(2, 15)):
        raise ValueError("Incomplete coverage")
    print("All cases from 2 through 14 verified by taking prefixes.")
