"""Check the transfer coefficients and Hessian inequalities at intrinsic degree."""

from fractions import Fraction
from functools import cache
from math import comb
from pathlib import Path
from runpy import run_path


ORIGINAL_EXTRA_CASES = (
    (15, 16, 16), (15, 15, 16), (17, 20, 45),
    (20, 21, 89), (20, 50, 45), (16, 16, 120),
)
ADDED_CASES = ((15, 15, 17), (25, 30, 31), (30, 30, 60), (20, 21, 130))


def verify(p, q, r, poly):
    m = min(q, r)
    degree = p + m
    shape = (p, q, r)

    @cache
    def F(s, k):
        return sum(
            comb(r, s - j) * comb(q, k + j) * comb(r + j - 1, j)
            for j in range(s + 1)
        )

    @cache
    def f(s, k):
        if s > p or k > m:
            return Fraction(0)
        return Fraction(comb(r, k) * F(s, k), comb(m, k))

    coefficients = [0] * (degree + 1)
    hessian_count = minor_count = 0
    for s in range(p + 1):
        for k in range(m + 1):
            coefficients[s + k] += F(s, k) * comb(p, s) * comb(r, k)
            u, v = p - s, m - k
            if u + v < 2:
                continue
            g, a, b = f(s, k), f(s + 1, k), f(s, k + 1)
            z = Fraction(u + v - 1, u + v)
            if r > q and s < p and k + 2 <= q:
                left = f(s + 1, k + 1) * b
                right = a * f(s, k + 2)
                assert left >= right, (shape, s, k, "adjacent minor", left - right)
                minor_count += 1
            if a:
                A = z - Fraction(u - 1, u) * g * f(s + 2, k) / a**2
                assert A > 0, (shape, s, k, "Hessian x diagonal", A)
            if b:
                B = z - Fraction(v - 1, v) * g * f(s, k + 2) / b**2
                assert B > 0, (shape, s, k, "Hessian y diagonal", B)
            if a and b:
                L = g * f(s + 1, k + 1) / (a * b)
                assert 0 < L < 1, (shape, s, k, "mixed ratio", L)
                assert A * B > (z - L)**2, (shape, s, k, "Hessian determinant")
            hessian_count += 1

    assert tuple(coefficients) == poly((p + 1,) + (1,) * (r - 1) + (q + 1,), True), shape
    for j in range(1, degree):
        left = coefficients[j]**2 * j * (degree - j)
        right = coefficients[j - 1] * coefficients[j + 1] * (j + 1) * (degree - j + 1)
        assert left > right, (shape, j, "intrinsic ULC")
    return hessian_count, minor_count


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    directory = Path(__file__).resolve().parent
    endpoint = directory / "endpoint.py"
    if not endpoint.is_file():
        endpoint = directory.parent / "transfer" / "test.py"
    poly = run_path(str(endpoint))["poly"]
    print(f"Endpoint transfer: {endpoint.relative_to(directory.parent)}")

    shapes = hessians = minors = 0
    for q in range(1, 13):
        for p in range(q + 1):
            for r in range(1, 18):
                h, m = verify(p, q, r, poly)
                shapes += 1
                hessians += h
                minors += m
    print(f"Original grid: {shapes} shapes, {hessians} Hessians, {minors} adjacent minors")

    for shape in ORIGINAL_EXTRA_CASES + ADDED_CASES:
        h, m = verify(*shape, poly)
        print(f"{shape}: {h} Hessians, {m} adjacent minors")
        shapes += 1
        hessians += h
        minors += m
    print(f"AUDIT_PASS: {shapes} shapes, {hessians} Hessians, {minors} adjacent minors")


if __name__ == "__main__":
    main()
