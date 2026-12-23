"""Finite-difference certificates for all p >= 50, a=3, 0 <= d <= 13."""
from fractions import Fraction
from math import comb, factorial, perm

START = 50
POINTS = (5, 8, 11, 15, 20, 25, 31, 38, 45, 55, 64, 73, 83, 94)


def positive(label, degree, fn):
    """Newton coefficients at START, plus one redundant vanishing difference."""
    row = [fn(p) for p in range(START, START + degree + 2)]
    if row[0] <= 0:
        raise ArithmeticError((label, "initial", row[0]))
    for order in range(degree + 1):
        if row[0] < 0:
            raise ArithmeticError((label, "difference", order, row[0]))
        row = [b-a for a,b in zip(row, row[1:])]
    if row != [0]:
        raise ArithmeticError((label, "degree"))


def target_gap(p, d, x):
    # Upper bound on the signed target normalized by its leading coefficient.
    jmax = 40
    lam = p * (p+d+1)
    total = 0
    for j in range(jmax + 1):
        count = comb(p,j) * comb(p+d,j+d)
        if j >= 3:
            count -= comb(p-2,j-3) * comb(p+d+2,j+d+3)
        total += count * (-x)**j * lam**(jmax-j)
    if 2*x > (jmax+2)*(jmax+2+d):
        raise ArithmeticError("geometric bound")
    err = Fraction(2*factorial(d)*x**(jmax+1), factorial(jmax+1)*factorial(jmax+1+d))
    return -Fraction(total, comb(p+d,d)) - err * lam**jmax


def derivative_lower(p, d, x, k):
    # Odd partial sum through j=31. Clear the full positive denominator.
    degree = 31
    den = p*(p+d+1)+x
    if x >= (degree+1)*(degree+1+d+k):
        raise ArithmeticError("alternating tail")
    num = 1
    for j in range(degree, 0, -1):
        power = degree+1-j
        num = (den**power * perm(degree,power) * perm(d+k+degree,power)
               - num*x*(p-k-j+1)*(p+d+k+j))
    return num


def main():
    if len(POINTS) != 14:
        raise ValueError("coverage")
    for d, x in enumerate(POINTS):
        lam = START*(START+d+1)
        if not (x > 0 and 3*x*(lam-d-2) > lam*(d+2)*(d+5)):
            raise ArithmeticError((d,"critical-point multiplier"))
        positive((d,"target"),80,lambda p: target_gap(p,d,x))
        # For k >= x-d-1 the first ratio is strictly below one.
        for k in range(2, x-d-1):
            positive((d,k),62,lambda p: derivative_lower(p,d,x,k))
        print(f"PASS a=3 c={d+3} d={d} X={x} p>={START}")


if __name__ == "__main__":
    main()
