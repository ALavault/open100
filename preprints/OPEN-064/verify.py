#!/usr/bin/env python3
"""Verification deterministe et autonome pour OPEN-064 (Variance des distances).

Usage (requires Python 3 and SciPy):
    python3 -I problems/OPEN-064/verify.py   (from the Zenodo source archive)
    python3 -I preprints/OPEN-064/verify.py  (from ALavault/open100)

Utilise fractions.Fraction pour toutes les identites rationnelles et polynomiales,
decimal.Decimal (precision 60) pour les constantes transcendantes et le temoin d=5,
et scipy.integrate pour des controles numeriques independants par quadrature.
"""

from __future__ import annotations

import math
from decimal import Decimal, getcontext
from fractions import Fraction
import warnings

import scipy.integrate as spi

getcontext().prec = 60


# ---------------------------------------------------------------------------
# Utilitaires exacts (polynomes, Pochhammer, Gamma en demi-entiers)
# ---------------------------------------------------------------------------

def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] += ai * bj
    return res


def poly_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    aa = a + [Fraction(0)] * (n - len(a))
    bb = b + [Fraction(0)] * (n - len(b))
    return [aa[i] - bb[i] for i in range(n)]


def poly_pow(a: list[Fraction], k: int) -> list[Fraction]:
    res = [Fraction(1)]
    for _ in range(k):
        res = poly_mul(res, a)
    return res


def poly_eval(p: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_shift(p: list[Fraction], s: Fraction) -> list[Fraction]:
    res = [Fraction(0)] * len(p)
    for k, c in enumerate(p):
        term = poly_mul([c], poly_pow([s, Fraction(1)], k))
        for j, t in enumerate(term):
            res[j] += t
    return res


def poch(a: Fraction, k: int) -> Fraction:
    r = Fraction(1)
    for j in range(k):
        r *= a + j
    return r


def binom_frac(a: Fraction, n: int) -> Fraction:
    return poch(a - n + 1, n) / math.factorial(n)


def gamma_half(two_x: int) -> tuple[Fraction, int]:
    """Retourne (rat, p) tel que Gamma(two_x / 2) = rat * pi^(p / 2)."""
    assert two_x >= 1
    if two_x % 2 == 0:
        return Fraction(math.factorial(two_x // 2 - 1)), 0
    k = (two_x - 1) // 2
    return Fraction(math.factorial(2 * k), (4 ** k) * math.factorial(k)), 1


def g_d_1_exact(d: int) -> tuple[Fraction, int]:
    """Retourne (rat, p) tel que g_d(1) = rat * pi^(p / 2)."""
    r1, p1 = gamma_half(d + 2)
    r2, p2 = gamma_half(2 * d + 2)
    r3, p3 = gamma_half(d + 3)
    r4, p4 = gamma_half(2 * d + 1)
    return (r1 * r2) / (r3 * r4), (p1 + p2 - p3 - p4)


def M_d_11_exact(d: int) -> tuple[Fraction, int]:
    """Retourne (rat, p) tel que M_d(1, 1) = rat * pi^(p / 2) (d >= 2)."""
    r1, p1 = gamma_half(d)
    r2, p2 = gamma_half(2 * d)
    r3, p3 = gamma_half(d + 1)
    r4, p4 = gamma_half(2 * d - 1)
    return (r1 * r2) / (r3 * r4), (p1 + p2 - p3 - p4)


def pi_decimal() -> Decimal:
    """Calcule pi a 60 chiffres via la formule de Machin."""
    def arctan_inv(n: int) -> Decimal:
        n2 = n * n
        term = Decimal(1) / Decimal(n)
        s = term
        k = 1
        while True:
            term = -term / n2
            add = term / (2 * k + 1)
            if add == 0:
                break
            s += add
            k += 1
        return s

    return Decimal(4) * (Decimal(4) * arctan_inv(5) - arctan_inv(239))


def to_decimal(rat: Fraction) -> Decimal:
    return Decimal(rat.numerator) / Decimal(rat.denominator)


def decimal_tanh(x: Decimal) -> Decimal:
    ex = x.exp()
    emx = (-x).exp()
    return (ex - emx) / (ex + emx)


def decimal_sech2(x: Decimal) -> Decimal:
    s = x.exp() + (-x).exp()
    return Decimal(4) / (s * s)


# ---------------------------------------------------------------------------
# Verification du Theoreme 1 (d = 1)
# ---------------------------------------------------------------------------

def verify_theorem_1() -> None:
    print("[1/4] Verification du Theoreme 1 (d = 1)...")

    # Union d'intervalles disjoints de longueur totale 1 : [a_i, a_i + len_i]
    # Test sur un exemple a 3 intervalles : [0, 0.2] U [0.7, 1.0] U [2.0, 2.5]
    # (sauts de h de tailles g_1 = 0.5 en t_1 = 0.2, et g_2 = 1.0 en t_2 = 0.5)
    intervals = [
        (Fraction(0), Fraction(1, 5)),
        (Fraction(7, 10), Fraction(1)),
        (Fraction(2), Fraction(5, 2)),
    ]
    total_len = sum(b - a for a, b in intervals)
    assert total_len == Fraction(1)

    # Calcul exact de E[|X - Y|] et E[|X - Y|^2] sur l'union d'intervalles
    def pair_e1(i1: tuple[Fraction, Fraction], i2: tuple[Fraction, Fraction]) -> Fraction:
        a, b = i1
        c, d = i2
        if (a, b) == (c, d):
            L = b - a
            return (L ** 3) / 3
        if b <= c:
            return (b - a) * (d - c) * ((c + d) / 2 - (a + b) / 2)
        return pair_e1(i2, i1)

    def pair_e2(i1: tuple[Fraction, Fraction], i2: tuple[Fraction, Fraction]) -> Fraction:
        a, b = i1
        c, d = i2
        # int_a^b int_c^d (x - y)^2 dx dy = |I2| int_I1 x^2 + |I1| int_I2 y^2 - 2 (int_I1 x)(int_I2 y)
        def m1(u: Fraction, v: Fraction) -> Fraction:
            return (v ** 2 - u ** 2) / 2

        def m2(u: Fraction, v: Fraction) -> Fraction:
            return (v ** 3 - u ** 3) / 3

        return (d - c) * m2(a, b) + (b - a) * m2(c, d) - 2 * m1(a, b) * m1(c, d)

    e1 = sum(pair_e1(i1, i2) for i1 in intervals for i2 in intervals)
    e2 = sum(pair_e2(i1, i2) for i1 in intervals for i2 in intervals)
    var_direct = e2 - e1 ** 2

    # Calcul via l'identite (1) :
    # sauts de h : (t_1=1/5, g_1=1/2), (t_2=1/2, g_2=1)
    jumps = [(Fraction(1, 5), Fraction(1, 2)), (Fraction(1, 2), Fraction(1))]
    cross_term = Fraction(2, 3) * sum(g * t * (1 - t) for t, g in jumps)

    # E[B] et E[B^2] pour B = sum_k g_k I_{t_k}
    e_b = sum(2 * g * t * (1 - t) for t, g in jumps)
    # E[I_s I_t] pour s <= t : P(U <= s, V > t) + P(V <= s, U > t) = 2 s (1 - t)
    e_b2 = Fraction(0)
    for t1, g1 in jumps:
        for t2, g2 in jumps:
            s, t = (t1, t2) if t1 <= t2 else (t2, t1)
            e_b2 += g1 * g2 * 2 * s * (1 - t)
    var_b = e_b2 - e_b ** 2
    var_identity = Fraction(1, 18) + cross_term + var_b

    assert var_direct == var_identity, (var_direct, var_identity)
    assert var_direct > Fraction(1, 18)
    assert cross_term > 0 and var_b >= 0

    # Cas d'egalite : intervalle [0, 1]
    assert pair_e1((Fraction(0), Fraction(1)), (Fraction(0), Fraction(1))) == Fraction(1, 3)
    assert pair_e2((Fraction(0), Fraction(1)), (Fraction(0), Fraction(1))) == Fraction(1, 6)
    assert Fraction(1, 6) - Fraction(1, 3) ** 2 == Fraction(1, 18)
    assert 4 * Fraction(1, 18) == Fraction(2, 9)

    print(f"  OK: identite exacte verifiee sur 3 intervalles : Var = {var_direct} = 1/18 + {cross_term} + {var_b}")


# ---------------------------------------------------------------------------
# Verification du Theoreme 2 (B_d, hypergeometrique, transition 4 <-> 5)
# ---------------------------------------------------------------------------

def verify_theorem_2() -> None:
    print("[2/4] Verification du Theoreme 2 (B_d et transition d=4 <-> 5)...")
    PI = pi_decimal()

    # 1. Identite de Chu-Vandermonde pour a_{2k}
    for d in range(2, 8):
        for k in range(7):
            s = Fraction(0)
            for j in range(k + 1):
                s += (
                    binom_frac(Fraction(1, 2), k + j)
                    * math.comb(k + j, 2 * j)
                    * (4 ** j)
                    * poch(Fraction(1, 2), j)
                    / poch(Fraction(d, 2), j)
                )
            exp_val = (
                poch(Fraction(-1, 2), k)
                * poch(Fraction(1 - d, 2), k)
                / (poch(Fraction(d, 2), k) * math.factorial(k))
            )
            assert s == exp_val, (d, k, s, exp_val)
            # Identite (-1)^k ((d+1)/2 - k)_k == ((1-d)/2)_k
            assert ((-1) ** k) * poch(Fraction(d + 1, 2) - k, k) == poch(Fraction(1 - d, 2), k)

    # 2. Formules exactes g_d(1), E_1(B_d), M_d(1,1), g_d'(1), rapport (7), rapport (8)
    for d in range(1, 13):
        gr, gp = g_d_1_exact(d)
        assert gp == (0 if d % 2 == 1 else -2)
        if d >= 2:
            mr, mp = M_d_11_exact(d)
            assert mp == gp
            assert gr / mr == Fraction(2 * d * d, (d + 1) * (2 * d - 1))
            # g_d'(1) = (d+1) g_d(1) - d M_d(1,1) = (d+1)/(2d) g_d(1)
            assert (d + 1) * gr - d * mr == Fraction(d + 1, 2 * d) * gr
        if d <= 10:
            gr2, gp2 = g_d_1_exact(d + 2)
            assert gp2 == gp
            assert gr2 / gr == Fraction(4 * (d + 2) ** 2 * (d + 1), (d + 3) * (2 * d + 3) * (2 * d + 1))
            u1 = Fraction(d + 1, 2 * d + 1) * gr * gr
            u2 = Fraction(d + 3, 2 * d + 5) * gr2 * gr2
            assert u2 / u1 == Fraction(
                16 * (d + 2) ** 4 * (d + 1),
                (d + 3) * (2 * d + 5) * (2 * d + 3) ** 2 * (2 * d + 1),
            )

    # 3. Polynomes exacts de la preuve de positivite et de transition d >= 5
    one = Fraction(1)
    N = poly_mul([Fraction(16)], poly_mul(poly_pow([Fraction(2), one], 4), [one, one]))
    D = poly_mul(
        [Fraction(3), one],
        poly_mul(
            [Fraction(5), Fraction(2)],
            poly_mul(poly_pow([Fraction(3), Fraction(2)], 2), [one, Fraction(2)]),
        ),
    )
    assert N == [Fraction(c) for c in (256, 768, 896, 512, 144, 16)]
    assert D == [Fraction(c) for c in (135, 549, 768, 488, 144, 16)]
    assert poly_sub(N, D) == [Fraction(c) for c in (121, 219, 128, 24, 0, 0)]

    # D(d)(d+2)(d+1) - N(d)d(d+3) = 8d^5 + 88d^4 + 373d^3 + 758d^2 + 735d + 270
    diff_u = poly_sub(
        poly_mul(D, poly_mul([Fraction(2), one], [one, one])),
        poly_mul(N, poly_mul([Fraction(0), one], [Fraction(3), one])),
    )
    assert diff_u == [Fraction(c) for c in (270, 735, 758, 373, 88, 8, 0, 0)]
    assert all(c >= 0 for c in diff_u)

    # (3d^2 - 2d - 1)^2 (2d + 1) - 16 d^5, decale en d = k + 9
    p_trans = poly_sub(
        poly_mul(poly_pow([Fraction(-1), Fraction(-2), Fraction(3)], 2), [one, Fraction(2)]),
        [Fraction(0)] * 5 + [Fraction(16)],
    )
    assert p_trans == [Fraction(c) for c in (1, 6, 6, -16, -15, 2)]
    p_shift9 = poly_shift(p_trans, Fraction(9))
    assert p_shift9 == [Fraction(c) for c in (8560, 18096, 6864, 1064, 75, 2)]
    assert all(c > 0 for c in p_shift9)

    # 4. Certificats exacts de Phi_d(0) - Phi_d(1) pour d = 1..8
    expected_odd = {
        1: Fraction(-1, 3),
        3: Fraction(-13, 175),
        5: Fraction(31, 3969),
        7: Fraction(26861, 552123),
    }
    assert Fraction(341, 43659) == Fraction(31, 3969)

    pi_lo = Fraction(314159, 100000)
    pi_hi = Fraction(314160, 100000)
    assert pi_lo < Fraction(int(PI * 10**12), 10**12) < pi_hi

    for d in range(1, 9):
        gr, gp = g_d_1_exact(d)
        A = Fraction(4 * d, 2 * d + 1) * gr * gr
        B = Fraction(4 * d * d, (2 * d + 1) * (d + 1)) * gr
        if d % 2 == 1:
            delta = A - B - 1
            assert delta == expected_odd[d], (d, delta, expected_odd[d])
            assert (delta < 0) if d <= 4 else (delta > 0)
        else:
            lo = A / (pi_hi ** 2) - B / pi_lo - 1
            hi = A / (pi_lo ** 2) - B / pi_hi - 1
            if d <= 4:
                assert hi < 0, (d, hi)
            else:
                assert lo > 0, (d, lo)

    # Verification de Phi_d'(1) > 0 pour d = 1..12 et de l'encadrement u_d > d/(d+1)
    for d in range(1, 13):
        gr, gp = g_d_1_exact(d)
        g_dec = to_decimal(gr) * (Decimal(1) if gp == 0 else (Decimal(1) / PI))
        u_dec = Decimal(d + 1) / Decimal(2 * d + 1) * g_dec * g_dec
        assert Decimal(d) / Decimal(d + 1) < u_dec < Decimal(1), (d, u_dec)

    # 5. Polynomes exacts g_3(r), g_5(r), G_5(t) + verification par quadrature
    g3_in = [Fraction(3, 4), Fraction(0), Fraction(1, 2), Fraction(0), Fraction(-1, 20)]
    assert sum(g3_in) == Fraction(6, 5)
    assert sum(k * g3_in[k] for k in range(len(g3_in))) == Fraction(4, 5)

    g5_in = [
        Fraction(5, 6), Fraction(0), Fraction(1, 2), Fraction(0),
        Fraction(-1, 14), Fraction(0), Fraction(1, 126),
    ]
    assert sum(g5_in) == Fraction(80, 63)
    assert sum(k * g5_in[k] for k in range(len(g5_in))) == Fraction(16, 21)
    assert Fraction(1) + Fraction(2, 7) - Fraction(1, 63) == Fraction(80, 63)
    assert Fraction(1) - Fraction(2, 7) + Fraction(3, 63) == Fraction(16, 21)

    for r in (0.0, 0.3, 0.7, 1.0, 1.5):
        val = float(poly_eval(g3_in, Fraction(str(r)))) if r <= 1 else (r + 1.0 / (5.0 * r))
        num, _ = spi.dblquad(
            lambda t, s: 1.5 * s * s * math.sqrt(r * r + s * s - 2 * r * s * t),
            0.0, 1.0, -1.0, 1.0, epsabs=1e-11, epsrel=1e-11,
        )
        assert abs(val - num) < 1e-10, (r, val, num)

    for r in (0.0, 0.25, 0.6, 1.0, 1.5):
        val = (
            float(poly_eval(g5_in, Fraction(str(r))))
            if r <= 1
            else (r + 2.0 / (7.0 * r) - 1.0 / (63.0 * r ** 3))
        )
        num, _ = spi.dblquad(
            lambda t, s: 5.0 * s ** 4 * 0.75 * (1.0 - t * t) * math.sqrt(r * r + s * s - 2 * r * s * t),
            0.0, 1.0, -1.0, 1.0, epsabs=1e-11, epsrel=1e-11,
        )
        assert abs(val - num) < 1e-10, (r, val, num)

    G5_in = [Fraction(0)] * (len(g5_in) + 5)
    for k, c in enumerate(g5_in):
        G5_in[k + 5] = 5 * c / (k + 5)
    assert G5_in[5] == Fraction(5, 6)
    assert G5_in[7] == Fraction(5, 14)
    assert G5_in[9] == Fraction(-5, 126)
    assert G5_in[11] == Fraction(5, 1386)
    assert sum(G5_in) == Fraction(800, 693)

    # 6. Temoin certifie en d = 5, r = 1/4 (precision 60 chiffres + encadrement d'intervalle)
    r_d = Decimal(1) / Decimal(4)
    target = Decimal(1) + r_d ** 5
    # Encadrement rigoureux de R = (1 + 4^-5)^(1/5)
    R_lo = Decimal("1.000195236250727634722382689948")
    R_hi = Decimal("1.000195236250727634722382689950")
    assert R_lo ** 5 < target < R_hi ** 5
    R_d = R_lo
    for _ in range(25):
        R_d = (4 * R_d + target / (R_d ** 4)) / 5
    assert abs(R_d ** 5 - target) < Decimal("1e-55")

    t_d = r_d / R_d
    E1_B5 = Decimal(800) / Decimal(693)
    E2_B5 = Decimal(10) / Decimal(7)
    Var_B5 = E2_B5 - E1_B5 ** 2
    G5_t = sum(to_decimal(c) * (t_d ** k) for k, c in enumerate(G5_in) if c != 0)
    E1_A5 = (R_d ** 11) * E1_B5 - Decimal(2) * (R_d ** 11) * G5_t + (r_d ** 11) * E1_B5
    E2_A5 = E2_B5 * (R_d ** 7 - r_d ** 7)
    Var_A5 = E2_A5 - E1_A5 ** 2
    diff_A5 = Var_A5 - Var_B5
    assert diff_A5 < Decimal("-2.2688e-6")

    # Verification croisee de E1_A5 par integrale radiale directe
    Rf = float(R_d)
    rf = float(r_d)

    def inner_5(s: float) -> float:
        return 5.0 * (
            (Rf ** 6 - s ** 6) / 6.0
            + (2.0 / 5.0) * s * s * (Rf ** 4 - s ** 4) / 4.0
            - (1.0 / 35.0) * s ** 4 * (Rf * Rf - s * s) / 2.0
        )

    e1_quad, _ = spi.quad(lambda s: 2.0 * 5.0 * s ** 4 * inner_5(s), rf, Rf, epsabs=1e-13, epsrel=1e-13)
    assert abs(e1_quad - float(E1_A5)) < 1e-12

    print(f"  OK: Var(A_5(1/4, R)) - Var(B_5) = {diff_A5:.12e} < 0 (60-digit working precision; strict sign certified in Lean 4)")


# ---------------------------------------------------------------------------
# Verification group 3: Theorems 3-4 (identity (13), Q <= 0, Rodrigues, Hessian)
# ---------------------------------------------------------------------------

def contra_norm(d: int, ell: int, t: float) -> float:
    """Polynome ultraspherique P_ell^{(d)}(t) normalise par P_ell^{(d)}(1) = 1."""
    if ell == 0:
        return 1.0
    if ell == 1:
        return t
    lam = (d - 2) / 2.0
    if lam == 0.0:
        return math.cos(ell * math.acos(max(-1.0, min(1.0, t))))
    c0, c1 = 1.0, 2.0 * lam * t
    for n in range(2, ell + 1):
        c0, c1 = c1, (2.0 * (n + lam - 1.0) * t * c1 - (n + 2.0 * lam - 2.0) * c0) / n
    norm = math.gamma(ell + 2.0 * lam) / (math.factorial(ell) * math.gamma(2.0 * lam))
    return c1 / norm


def verify_theorem_3() -> None:
    print("[3/4] Verification des Theoremes 3-4 (stabilite locale, Schoenberg, hessienne)...")
    PI = pi_decimal()

    # 1. Verification exacte de l'identite (13) et de Q(nu) <= 0 sur une couronne en d = 3
    # A_3(r, R) avec r = 1/2, R = (1 + 1/8)^(1/3)
    r_d = Decimal(1) / Decimal(2)
    target = Decimal(1) + r_d ** 3
    R_d = Decimal("1.04")
    for _ in range(25):
        R_d = (2 * R_d + target / (R_d ** 2)) / 3
    assert abs(R_d ** 3 - target) < Decimal("1e-55")

    def g3_dec(x: Decimal) -> Decimal:
        if x <= 1:
            return Decimal(3) / 4 + x * x / 2 - (x ** 4) / 20
        return x + Decimal(1) / (5 * x)

    def G3_dec(t: Decimal) -> Decimal:
        # 3 int_0^t s^2 (3/4 + s^2/2 - s^4/20) ds = 3/4 t^3 + 3/10 t^5 - 3/140 t^7
        return Decimal(3) / 4 * t ** 3 + Decimal(3) / 10 * t ** 5 - Decimal(3) / 140 * t ** 7

    def G3_out_dec(t: Decimal) -> Decimal:
        # G3(1) + 3 int_1^t s^2 (s + 1/(5s)) ds = 36/35 + 3/4(t^4 - 1) + 3/10(t^2 - 1)
        return Decimal(36) / 35 + Decimal(3) / 4 * (t ** 4 - 1) + Decimal(3) / 10 * (t ** 2 - 1)

    E1_B3 = Decimal(36) / 35
    E2_B3 = Decimal(6) / 5
    Var_B3 = E2_B3 - E1_B3 ** 2
    E1_A3 = (R_d ** 7) * E1_B3 - 2 * (R_d ** 7) * G3_dec(r_d / R_d) + (r_d ** 7) * E1_B3
    E2_A3 = E2_B3 * (R_d ** 5 - r_d ** 5)
    Var_A3 = E2_A3 - E1_A3 ** 2

    # Termes de l'identite (13) : nu = 1_{B(0,R)\B(0,1)} - 1_{B(0,r)}
    int_g_nu = (G3_out_dec(R_d) - G3_dec(Decimal(1))) - G3_dec(r_d)
    A_nu = 2 * int_g_nu
    Q_nu = (E1_A3 - E1_B3) - A_nu
    int_r2_nu = Decimal(3) / 5 * (R_d ** 5 - 1 - r_d ** 5)
    D_nu = int_r2_nu - 2 * E1_B3 * int_g_nu
    rhs = 2 * D_nu - 2 * E1_B3 * Q_nu - (A_nu + Q_nu) ** 2
    assert abs((Var_A3 - Var_B3) - rhs) < Decimal("1e-50")
    assert D_nu > 0 and Q_nu < 0 and Var_A3 > Var_B3

    # 2. Normalisation de Rodrigues P_ell^{(d)}(1) = 1
    for d in range(2, 6):
        for ell in range(5):
            alpha = Fraction(2 * ell + d - 3, 2)
            prod = Fraction(1)
            for j in range(ell):
                prod *= alpha - j
            assert prod == poch(Fraction(d - 1, 2), ell)

    # 3. Verification de la formule exacte (18) de kappa_ell(d) par quadrature
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", spi.IntegrationWarning)
        for d in (2, 3, 4, 5):
            mr, mp = M_d_11_exact(d)
            k0 = float(to_decimal(mr) * (Decimal(1) if mp == 0 else (Decimal(1) / PI)))
            den, _ = spi.quad(lambda t: (1 - t * t) ** ((d - 3) / 2), -1, 1, epsabs=1e-12, epsrel=1e-12)
            for ell in range(5):
                num, _ = spi.quad(
                    lambda t: (1 - t * t) ** ((d - 3) / 2) * math.sqrt(2 - 2 * t) * contra_norm(d, ell, t),
                    -1, 1, epsabs=1e-12, epsrel=1e-12,
                )
                kn = num / den
                kf = k0 * float(poch(Fraction(-1, 2), ell) / poch(Fraction(2 * d - 1, 2), ell))
                assert abs(kn - kf) < 1e-9, (d, ell, kn, kf)
                if ell >= 1:
                    assert kf < 0

    # 4. Identite exacte de translation (ell = 1) : d Phi_d'(1) - 2 E_1 d^2 kappa_1(d) == 2d
    for d in range(2, 9):
        gr, gp = g_d_1_exact(d)
        mr, mp = M_d_11_exact(d)
        e1_r = Fraction(2 * d, 2 * d + 1) * gr
        k1_r = -mr / (2 * d - 1)
        # Phi_d'(1) = 2 - 2 E_1 g_d'(1), et E_1 * g_d'(1) est rationnel ou rat / pi^2
        # Comme gp == mp, E_1 * k1 a la meme puissance de pi que u_d !
        # Verification purement rationnelle des coefficients de pi^gp :
        assert -2 * e1_r * (d ** 2) * k1_r == 2 * d * Fraction(d + 1, 2 * d + 1) * gr * gr

    # 5. Controle exact de l'ellipse en d = 2, ell = 2
    g2_r, g2_p = g_d_1_exact(2)
    m2_r, m2_p = M_d_11_exact(2)
    assert g2_r == Fraction(32, 9) and g2_p == -2
    assert m2_r == Fraction(4, 1) and m2_p == -2
    k2_2_r = m2_r * poch(Fraction(-1, 2), 2) / poch(Fraction(3, 2), 2)
    assert k2_2_r == Fraction(-4, 15)  # kappa_2(2) = -4 / (15 pi)

    E1_B2 = to_decimal(Fraction(128, 45)) / PI
    phi2_p1 = Decimal(2) - Decimal(6) / 5 * (to_decimal(g2_r) / PI) ** 2
    k2_2 = to_decimal(k2_2_r) / PI
    hess_ell2 = (Decimal(2) * phi2_p1 - Decimal(8) * E1_B2 * k2_2) * (Decimal(1) / 2)
    exact_ellipse = Decimal(2) - Decimal(3) / 2 * E1_B2 ** 2
    assert abs(hess_ell2 - exact_ellipse) < Decimal("1e-55")

    # Comparaison par difference finie directe sur l'ellipse a = e^eps, b = e^-eps
    def var_ellipse(eps: float) -> float:
        a, b = math.exp(eps), math.exp(-eps)
        e2 = (a * a + b * b) / 2.0
        ang, _ = spi.quad(
            lambda t: math.sqrt(a * a * math.cos(t) ** 2 + b * b * math.sin(t) ** 2),
            0.0, 2.0 * math.pi, epsabs=1e-13, epsrel=1e-13,
        )
        e1 = float(E1_B2) * ang / (2.0 * math.pi)
        return e2 - e1 * e1

    eps = 1e-4
    fd = (var_ellipse(eps) - 2.0 * var_ellipse(0.0) + var_ellipse(-eps)) / (2.0 * eps * eps)
    assert abs(fd - float(exact_ellipse)) < 1e-6

    print(f"  OK: ellipse d=2, l=2 -> 2 - (3/2)E_1(B_2)^2 = {exact_ellipse:.10f} (FD={fd:.10f})")


# ---------------------------------------------------------------------------
# Verification group 4: Theorem 5 (asymptotics d -> inf and optimality of L*)
# ---------------------------------------------------------------------------

def verify_theorem_4() -> None:
    print("[4/4] Verification du Theoreme 5 (asymptotique d -> inf et couronne optimale)...")

    # 1. Coefficients rationnels exacts de Stirling pour B_d
    def gamma_ratio_c1_c2(a: Fraction, b: Fraction) -> tuple[Fraction, Fraction]:
        c1 = (a * (a - 1) - b * (b - 1)) / 2
        c2 = -(a * (a - 1) * (2 * a - 1) - b * (b - 1) * (2 * b - 1)) / 12
        return c1, c2

    c1_a, c2_a = gamma_ratio_c1_c2(Fraction(1), Fraction(3, 2))
    c1_b, c2_b = gamma_ratio_c1_c2(Fraction(1), Fraction(1, 2))
    g_c1 = 2 * c1_a + c1_b
    g_c2 = 4 * c2_a + c2_b
    assert g_c1 == Fraction(-5, 8) and g_c2 == Fraction(1, 2)

    # ln((2d/(2d+1))^2) = -2 ln(1 + 1/(2d)) = -1/d + 1/(4 d^2) + O(d^-3)
    A = Fraction(-1) + 2 * g_c1
    B = Fraction(1, 4) + 2 * g_c2
    assert A == Fraction(-9, 4) and B == Fraction(5, 4)
    e1sq_c1 = A
    e1sq_c2 = B + A * A / 2
    assert e1sq_c1 == Fraction(-9, 4) and e1sq_c2 == Fraction(121, 32)
    # E_2/2 = d/(d+2) = 1 - 2/d + 4/d^2 + O(d^-3)
    assert 2 * (Fraction(-2) - e1sq_c1) == Fraction(1, 2)
    assert 2 * (Fraction(4) - e1sq_c2) == Fraction(7, 16)

    # Verification numerique de Var(B_d) = 1/(2d) + 7/(16 d^2) + O(d^-3)
    prev_res = None
    for d in (200, 400, 800):
        ln_g = math.lgamma((d + 2) / 2) + math.lgamma(d + 1) - math.lgamma((d + 3) / 2) - math.lgamma(d + 0.5)
        var = 2 * d / (d + 2) - (2 * d / (2 * d + 1) * math.exp(ln_g)) ** 2
        res = (var - 0.5 / d - 7.0 / (16.0 * d * d)) * (d ** 3)
        if prev_res is not None:
            assert abs(res - prev_res) < 0.05
        prev_res = res

    # 2. Algebre exacte du developpement radial (23)-(24) -> (20)
    # E_1 / sqrt(2) = 1 + (m - 1/8)/d + (m^2/2 - m/8 + 3V/4 - 15/128)/d^2
    # Test en (m=-1, V=1) (cas de B_d)
    m_b, V_b = Fraction(-1), Fraction(1)
    f1 = m_b - Fraction(1, 8)
    f2 = m_b * m_b / 2 - m_b / 8 + 3 * V_b / 4 - Fraction(15, 128)
    assert 2 * f1 == e1sq_c1
    assert 2 * f2 + f1 * f1 == e1sq_c2

    # Moments exacts de t = <U1, U2> sur S^{d-1}
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", spi.IntegrationWarning)
        for d in (3, 5, 10):
            den, _ = spi.quad(lambda t: (1 - t * t) ** ((d - 3) / 2), -1, 1, epsabs=1e-13, epsrel=1e-13)
            for k in (1, 2, 3):
                mk, _ = spi.quad(lambda t: t ** (2 * k) * (1 - t * t) ** ((d - 3) / 2), -1, 1, epsabs=1e-13, epsrel=1e-13)
                expected = float(poch(Fraction(1, 2), k) / poch(Fraction(d, 2), k))
                assert abs(mk / den - expected) < 1e-12

    # 3. Resolution haute precision de L* = 3 tanh(L*/2) + certificat de signe
    def gamma_fn(L: Decimal) -> Decimal:
        return L - Decimal(3) * decimal_tanh(L / 2)

    def psi_dec(L: Decimal) -> Decimal:
        e = (-L).exp()
        om = Decimal(1) - e
        return -om.ln() + L * e / om - (L * L * e) / (om * om)

    L = Decimal("2.575679")
    for _ in range(30):
        L = L - gamma_fn(L) / (Decimal(1) - Decimal(3) / 2 * decimal_sech2(L / 2))
    assert abs(gamma_fn(L)) < Decimal("1e-55")
    assert gamma_fn(Decimal("2.575678909920331")) < 0 < gamma_fn(Decimal("2.575678909920332"))

    alpha = (-L).exp()
    om = Decimal(1) - alpha
    psi_star = psi_dec(L)
    psi_simp = -om.ln() + (L * L - 2 * L - 3) / 4
    assert abs(psi_star - psi_simp) < Decimal("1e-55")
    assert str(L).startswith("2.575678909920331")
    assert str(alpha).startswith("0.0761021387592299")
    assert str(psi_star).startswith("-0.3001552399749279")
    c2_star = Decimal(7) / Decimal(16) + psi_star
    assert str(c2_star).startswith("0.1373447600250720")

    # 4. Verification numerique de la couronne A_d(rho R, R) pour L = 2 en d = 41, 81
    L_test = 2.0
    target_c2 = 7.0 / 16.0 + float(psi_dec(Decimal("2")))
    errs = []
    for d in (41, 81):
        rho = math.exp(-L_test / d)
        R = (1.0 - math.exp(-L_test)) ** (-1.0 / d)
        e2 = (2.0 * d / (d + 2.0)) * (R ** (d + 2) - (rho * R) ** (d + 2))
        n_terms = (d - 1) // 2 + 1
        ck = [1.0]
        for k in range(1, n_terms):
            ck.append(ck[-1] * (-0.5 + k - 1) * ((1 - d) / 2 + k - 1) / ((d / 2 + k - 1) * k))
        tot = 0.0
        for k, c in enumerate(ck):
            a = d - 2 * k + 1
            tot += c * ((1 - rho ** (d + 2 * k)) / (d + 2 * k) - (1 - rho ** (2 * d + 1)) / (2 * d + 1)) / a
        e1 = 2.0 * d * d * (R ** (2 * d + 1)) * tot
        c2_num = d * d * ((e2 - e1 * e1) - 0.5 / d)
        errs.append(abs(c2_num - target_c2))
    assert errs[1] < 0.6 * errs[0] and errs[1] < 0.01, errs

    # 5. Verification de l'inegalite de bathtub (22) sur un ensemble deconnecte S subset R
    def f_moments(ivs: list[tuple[float, float]]) -> tuple[float, float, float, float]:
        Z = sum(math.exp(-a) - math.exp(-b) for a, b in ivs)
        m1 = sum((a + 1) * math.exp(-a) - (b + 1) * math.exp(-b) for a, b in ivs) / Z
        m2 = sum((a * a + 2 * a + 2) * math.exp(-a) - (b * b + 2 * b + 2) * math.exp(-b) for a, b in ivs) / Z
        V = m2 - m1 * m1
        return Z, m1, V, -math.log(Z) - m1 + V

    S_disc = [(-0.5, 0.2), (1.0, 2.3), (3.5, 5.0)]
    Z_S, mu_S, _, F_S = f_moments(S_disc)
    center = mu_S + 0.5
    lo, hi = 0.0, 20.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        z_mid = math.exp(-(center - mid)) - math.exp(-(center + mid))
        if z_mid < Z_S:
            lo = mid
        else:
            hi = mid
    r_opt = 0.5 * (lo + hi)
    Z_I, mu_I, _, F_I = f_moments([(center - r_opt, center + r_opt)])
    assert abs(Z_S - Z_I) < 1e-12
    assert F_S - F_I >= (mu_I - mu_S) ** 2 - 1e-12
    assert F_I >= float(psi_star) - 1e-12

    print(
        f"  OK: L* = {L:.12f}, alpha* = {alpha:.12f}, "
        f"Psi(L*) = {psi_star:.12f}, 7/16+Psi* = {c2_star:.12f}"
    )


def main() -> None:
    verify_theorem_1()
    verify_theorem_2()
    verify_theorem_3()
    verify_theorem_4()
    print("\nTOUTES LES VERIFICATIONS OPEN-064 ONT REUSSI (exit 0).")


if __name__ == "__main__":
    main()
