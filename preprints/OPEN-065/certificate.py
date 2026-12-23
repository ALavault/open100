"""Exact upper certificate for sums of m distinct vertices of the 7-cube."""
from itertools import accumulate


def frontier(candidates):
    kept = []
    prefixes = []
    for vector in sorted(candidates, reverse=True):
        sums = tuple(accumulate(vector))
        if any(all(x <= y for x, y in zip(sums, other)) for other in prefixes):
            continue
        kept.append(vector)
        prefixes.append(sums)
    return kept


def cube(dimension, limit):
    rows = [[()], [()]]
    for d in range(1, dimension + 1):
        half = 2 ** (d - 1)
        new = []
        for m in range(min(limit, 2 * half) + 1):
            candidates = set()
            for a in range(max(0, m - half), m // 2 + 1):
                for left in rows[a]:
                    for right in rows[m - a]:
                        v = [x + y for x, y in zip(left, right)]
                        v.append(m - 2 * a)
                        candidates.add(tuple(sorted(v, reverse=True)))
            new.append(frontier(candidates))
        rows = new
    return rows


def sign_surd(p, q):
    """Sign of p + q sqrt(3), for integers p and q."""
    if q < 0:
        return -sign_surd(-p, -q)
    if p >= 0:
        return int(p + q > 0)
    return (3 * q * q > p * p) - (3 * q * q < p * p)


if __name__ == "__main__":
    equality = []
    for m, row in enumerate(cube(7, 23)):
        squared = max(sum(x * x for x in v) for v in row)
        p, q = 2 * (16 - m), 2 * (m - 8)
        sign = sign_surd(p*p + 3*q*q - squared, 2*p*q)
        if sign < 0:
            raise ArithmeticError((m, squared))
        if sign == 0:
            equality.append(m)
        print(m, squared)
    print("Equality:", equality)
