#!/usr/bin/python3
"""Check the critical-point congruence and real-root bound on a finite grid."""

from sympy import Poly, QQ, Rational, symbols

from check import row_word_counts
from cross3 import expand, jacobi


def main():
    v, y = symbols("v y")
    variable = Poly(v, v, domain=QQ)
    y_poly = Poly(y, y, domain=QQ)
    one_minus_y = 1 - y_poly
    congruence_failures = 0
    bound_failures = 0
    cases = 0

    for p in range(2, 15):
        for d in range(7):
            f = Poly.from_list(jacobi(p, 0, d)[::-1], y, domain=QQ)
            derivative = f.diff()
            r = Poly(Rational(-p, p + d + 2), v, domain=QQ)
            s = r * (2 - (d + 2) * variable)

            for a in range(1, p):
                cases += 1
                polynomial = Poly.from_list(
                    expand(row_word_counts(p, p + d, a))[::-1], y, domain=QQ
                )
                factor = y_poly ** (a - 1)
                scaled_multiplier = factor
                for (power,), coefficient in r.terms():
                    if coefficient:
                        scaled_multiplier += (
                            coefficient * y_poly ** (a - 1 - power) * one_minus_y ** power
                        )
                remainder = (factor * polynomial - f * scaled_multiplier).rem(derivative)
                if not remainder.is_zero:
                    congruence_failures += 1
                    print(f"Congruence failure {(p, d, a)}: {remainder.as_expr()}")

                real_roots = polynomial.count_roots()
                deficit = polynomial.degree() - real_roots
                bound = 2 * ((a - 1) // 2)
                if deficit > bound:
                    bound_failures += 1
                    print(f"Bound failure {(p, d, a)}: {deficit} > {bound}")

                if a + 1 < p:
                    h = d + 2 * a + 1
                    lam = (p - a - 1) * (p + d + a + 2)
                    denominator = (p - a + 1) * (p + d + a + 2)
                    inverse = Rational(1, denominator)
                    next_r = (lam * r + h * s) * inverse
                    s = (lam + 2 * h) * s * inverse - (h + 1) * variable * next_r
                    r = next_r

    print(f"Congruence: {cases - congruence_failures}/{cases} passed.")
    print(f"Root bound: {cases - bound_failures}/{cases} passed.")
    return int(bool(congruence_failures or bound_failures))


if __name__ == "__main__":
    raise SystemExit(main())
