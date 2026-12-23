#!/usr/bin/env python3
"""Check the Jacobi identity and threshold signs in exact arithmetic."""

from math import comb

from check import row_word_counts


def expand(weights):
    """Expand sum_i weights[i] * (y - 1)**i * y**(n - i)."""
    degree = len(weights) - 1
    return [
        (-1) ** (degree - power)
        * sum(weights[i] * comb(i, degree - power) for i in range(degree - power, degree + 1))
        for power in range(degree + 1)
    ]


def jacobi(degree, alpha, beta):
    return expand([
        comb(degree + alpha, degree - i) * comb(degree + beta, i)
        for i in range(degree + 1)
    ])


def scaled_value(coefficients, numerator, denominator):
    """Return denominator**degree times the value at numerator/denominator."""
    result = coefficients[-1]
    scale = denominator
    for coefficient in reversed(coefficients[:-1]):
        result = numerator * result + scale * coefficient
        scale *= denominator
    return result


def main():
    coefficient_checks = 0
    sign_checks = 0
    for d, x in enumerate((55, 64, 73, 83, 94), start=9):
        for p in (4, 10, 49, 50, 51, 60):
            h = expand(row_word_counts(p, p + d, 3))
            f = jacobi(p, 0, d)
            expected = f.copy()
            for power, coefficient in enumerate(jacobi(p - 4, 2, d + 6), start=3):
                expected[power] += coefficient
                expected[power + 1] -= coefficient
            for power, (actual, predicted) in enumerate(zip(h, expected)):
                if actual != predicted:
                    raise AssertionError((p, d, power, "coefficient", actual, predicted))
                coefficient_checks += 1

            if p >= 50:
                denominator = p * (p + d + 1) + x
                if (-1) ** p * scaled_value(h, x, denominator) >= 0:
                    raise AssertionError((p, d, "H sign"))
                sign_checks += 1
                for k in range(2, p + 1):
                    # These are the coefficients of F^(k) divided by k!.
                    derivative = [comb(i, k) * f[i] for i in range(k, p + 1)]
                    if (-1) ** (p - k) * scaled_value(derivative, x, denominator) <= 0:
                        raise AssertionError((p, d, k, "derivative sign"))
                    sign_checks += 1

    print(f"Checked {coefficient_checks} coefficients and {sign_checks} strict signs.")


if __name__ == "__main__":
    main()
