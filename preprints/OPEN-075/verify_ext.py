#!/usr/bin/env python3
"""
Exact zero-float extension verifier for OPEN-075 (Matrix product rearrangement).

Uses ONLY Python standard library modules (`fractions.Fraction`, `math.isqrt`,
`sys`, `time`) with ZERO floating-point operations anywhere in the script.

Verifies:
1. Extension 1 (m >= 3 positive definite matrices):
   - m = 3, p = q = r = 1 over S_2^{++}(Q): all 6 permutations share tr = 209,
     while norms partition into 3 reversal classes taking 2 distinct squared
     Frobenius values (36461 and 2660861), differing by factor > 72 (in ||.||_F^2
     and ||.||_op^2, hence > 8 in ||.||_op).
   - m = 3, p = q = r = 1 over H_2^{++}(Q[i]): exact Gaussian-rational witness with
     Im tr(ABC) = -1 != 0, Re tr and |tr|^2 invariant across all 6 permutations.
   - m = 3 over S_2^{++}(Q): exact witness with tr(ABC) < 0 and tr(A^2 B^2 C^2) < 0,
     contrasting with m = 2 where tr(A^p B^q) > 0 unconditionally.
   - m = 3, p = q = r = 2 over S_2^{++}(Z): single integer triple A, B, C refuting
     (ABC)^2, ABCCBA, and ABACBC against A^2 B^2 C^2 in tr, ||.||_F, ||.||_op, and
     every unitarily invariant norm (and refuting ALL 6 ordered products in tr).
   - m = 3, degree (3, 2, 2) over S_3^{++}(Q): order-independent failure of
     A^2 B A B C^2 against ALL 6 ordered products A_{pi(1)}^{p_1} A_{pi(2)}^{p_2} A_{pi(3)}^{p_3}.
   - m = 3, degree (2, 2, 2) over S_3^{++}(Q): pairwise distinct rational SPD triple
     A, B, C such that A^2 C B C B beats ALL 6 ordered products by factor > 1.37.

2. Extension 2 (Complex Hermitian PD, Schatten p-norms, Ky Fan k-norms, compound matrices):
   - Fixed-pair norm separation on A^2BAB vs A^3B^2 in S_3^{++}(Q):
     at (eps, lam, delta) = (1/50, 1/10, 1/1000), ||W||_op > ||O||_op and
     ||W||_4 > ||O||_4 while ||W||_F < ||O||_F;
     at (1/500, 1/50, 1/100000), ALL THREE satisfy ||W|| > ||O|| simultaneously.
   - Genuinely complex Hermitian PD matrices in H_3^{++}(Q[i]) verifying:
     (D)-valid words A^2BABA <= A^4B^2 and ABA^2B <= A^3B^2 in exact ||.||_F^2,
     ||.||_4^4, and complex-conjugated A^2BAB > A^3B^2 witness via rational
     unitary conjugation (certified operator-norm ratio > 1.02).
   - Exact exterior compound matrix wedge^2 homomorphism check (on a real rational pair):
     wedge^2(ABA) = (wedge^2 A)(wedge^2 B)(wedge^2 A) and
     ||wedge^2(ABA)||_F^2 <= ||wedge^2(A^2 B)||_F^2.
   - Failure of naive Cordes inequality |||X^s Y^s||| <= |||XY|||^s for p < inf
     and Ky Fan k >= 2 (exact witness X = Y = I_n, n >= k, s = 1/2).

3. Extension 3 (Quantitative exact 2x2 extremal ratios in condition number kappa):
   - Exact algebraic identity b^2 - 2*k1*k2*a^2 = (k1^2 + k2^2)*(k1^2*k2^2 + 1),
     endpoint bounds, and Cayley-Hamilton identities tr(ABAB) = tr(AB)^2 - 2*k1*k2
     and tr(A^2 B^2) = a*tr(AB) - b (checked on finite parameter grids).
   - Exact rational Pythagorean-rotation tests (both (c, s) and (s, c) orientations,
     1 <= n < m < 60, gcd(m, n) = 1) approaching Phi(k, k) for tr(ABAB)/tr(A^2 B^2)
     and Phi(k^2, k) for ||ABA||_F^2/||A^2 B||_F^2 for k in {2, 3, 5, 10, 20, 50},
     asserting certified upper gap < 5e-6 for all 12 entries and checking the
     weaker finite envelope bounds 6.828 * k^3 / (k + 1)^4 <= Phi_lo and
     k * Phi_hi < 7 (plus k * Phi2_hi < 5).
   - Finite consistency check of the 2x2 equal-determinant norm identity on a
     selected pair (F^2 >= 2|det| and equality of determinants).

4. Table 1 exact target certification & independent left-peeling equivalence:
   - Direct exact rational target-based Sylvester certification for ALL 13 printed
     thresholds in Table 1 (no rounding ambiguity).
   - Exhaustive independent Boolean comparison of (D), (MIS <= 1), and left peeling
     for ALL canonical non-trivial binary words of lengths L = 3..12.

Usage:
  python3 -I problems/OPEN-075/verify_ext.py   (from the Zenodo source archive)
  python3 -I preprints/OPEN-075/verify_ext.py  (from ALavault/open100)
"""

from fractions import Fraction
import itertools
import math
import sys
import time


# ---------------------------------------------------------------------------
# Exact real rational matrix utilities (Fraction only, zero floats)
# ---------------------------------------------------------------------------

def mat_eye(n):
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_mul(X, Y):
    n = len(X)
    m = len(Y[0])
    klen = len(Y)
    return [
        [sum((X[i][k] * Y[k][j] for k in range(klen)), Fraction(0)) for j in range(m)]
        for i in range(n)
    ]


def mat_T(X):
    return [[X[j][i] for j in range(len(X))] for i in range(len(X[0]))]


def mat_tr(X):
    return sum((X[i][i] for i in range(len(X))), Fraction(0))


def mat_frob2(X):
    return sum((x * x for row in X for x in row), Fraction(0))


def mat_schatten4_4(X):
    """Exact ||X||_4^4 = tr((X^T X)^2)."""
    XtX = mat_mul(mat_T(X), X)
    return mat_tr(mat_mul(XtX, XtX))


def mat_pow(X, e):
    res = mat_eye(len(X))
    base = X
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        e >>= 1
        if e:
            base = mat_mul(base, base)
    return res


def mat_vec(X, v):
    return [sum((X[i][j] * v[j] for j in range(len(v))), Fraction(0)) for i in range(len(X))]


def vec_norm2(v):
    return sum((x * x for x in v), Fraction(0))


def det2(M):
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def det3(M):
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def is_spd_2x2(M):
    return M[0][1] == M[1][0] and M[0][0] > 0 and det2(M) > 0


def is_spd_3x3(M):
    if len(M) != 3 or any(len(row) != 3 for row in M):
        return False
    for i in range(3):
        for j in range(i + 1, 3):
            if M[i][j] != M[j][i]:
                return False
    d1 = M[0][0]
    d2 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    d3 = det3(M)
    return d1 > 0 and d2 > 0 and d3 > 0


def eval_word(w, mats):
    n = len(next(iter(mats.values())))
    M = mat_eye(n)
    for ch in w:
        M = mat_mul(M, mats[ch])
    return M


def certify_op_ratio_gt(W, O, v, target_num, target_den):
    """
    Certify strictly in exact rational arithmetic that
    ||W||_op / ||O||_op > target_num / target_den (for 3x3 real matrices).
    """
    vn2 = vec_norm2(v)
    assert vn2 > 0
    lo_sq = vec_norm2(mat_vec(W, v)) / vn2
    t = Fraction(target_num, target_den)
    c2 = lo_sq / (t * t)
    # Strict positivity of (lo_sq / t^2) I - O^T O implies ||O||_op^2 < lo_sq / t^2,
    # hence ||W||_op^2 / ||O||_op^2 >= lo_sq / ||O||_op^2 > t^2.
    OtO = mat_mul(mat_T(O), O)
    gap = [
        [(c2 if i == j else Fraction(0)) - OtO[i][j] for j in range(3)]
        for i in range(3)
    ]
    assert is_spd_3x3(gap), f"Failed to certify ||W||/||O|| > {t}"
    return True


def fmt_dec(q, digits=6):
    """Exact decimal truncation (floor) of a nonnegative Fraction (zero floats)."""
    assert q >= 0
    scale = 10 ** digits
    scaled = (q.numerator * scale) // q.denominator
    ip, fp = divmod(scaled, scale)
    return f"{ip}.{fp:0{digits}d}"


def fmt_dec_ceil(q, digits=6):
    """Exact decimal ceiling upper bound of a nonnegative Fraction (zero floats)."""
    assert q >= 0
    scale = 10 ** digits
    scaled = (q.numerator * scale + q.denominator - 1) // q.denominator
    ip, fp = divmod(scaled, scale)
    return f"{ip}.{fp:0{digits}d}"


def isqrt_frac_bounds(q, scale_exp=20):
    """
    Return exact rational (lo, hi) with lo^2 <= q <= hi^2 and hi - lo <= 10^{-scale_exp}.
    """
    assert q >= 0
    S = 10 ** scale_exp
    val = (q.numerator * S * S) // q.denominator
    r = math.isqrt(val)
    lo = Fraction(r, S)
    hi = Fraction(r + 1, S)
    assert lo * lo <= q and q <= hi * hi
    return lo, hi


def drury_pair(eps, lam, delta):
    A = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), lam, Fraction(0)],
        [Fraction(0), Fraction(0), delta],
    ]
    u = [Fraction(0), Fraction(1), Fraction(1)]
    w0 = [Fraction(1), Fraction(1), Fraction(-1)]
    v0 = [Fraction(-2), Fraction(1), Fraction(-1)]
    B = [
        [u[i] * u[j] + eps * w0[i] * w0[j] + delta * v0[i] * v0[j] for j in range(3)]
        for i in range(3)
    ]
    return A, B


# ---------------------------------------------------------------------------
# Exact Gaussian rational Q[i] matrix utilities (pairs (re, im) of Fraction)
# ---------------------------------------------------------------------------

Z0 = (Fraction(0), Fraction(0))
Z1 = (Fraction(1), Fraction(0))


def c_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def c_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def c_mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def c_conj(x):
    return (x[0], -x[1])


def c_abs2(x):
    return x[0] * x[0] + x[1] * x[1]


def c_eye(n):
    return [[Z1 if i == j else Z0 for j in range(n)] for i in range(n)]


def c_mul_mat(X, Y):
    n = len(X)
    m = len(Y[0])
    klen = len(Y)
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            acc = Z0
            for k in range(klen):
                acc = c_add(acc, c_mul(X[i][k], Y[k][j]))
            row.append(acc)
        out.append(row)
    return out


def c_adj(X):
    return [[c_conj(X[j][i]) for j in range(len(X))] for i in range(len(X[0]))]


def c_tr(X):
    acc = Z0
    for i in range(len(X)):
        acc = c_add(acc, X[i][i])
    return acc


def c_frob2(X):
    return sum((c_abs2(x) for row in X for x in row), Fraction(0))


def c_schatten4_4(X):
    """Exact ||X||_4^4 = Re tr((X^* X)^2) for Hermitian PSD X^* X."""
    XhX = c_mul_mat(c_adj(X), X)
    t = c_tr(c_mul_mat(XhX, XhX))
    assert t[1] == 0
    return t[0]


def c_is_hpd_2x2(M):
    if M[0][0][1] != 0 or M[1][1][1] != 0:
        return False
    if c_conj(M[0][1]) != M[1][0]:
        return False
    d1 = M[0][0][0]
    d2 = M[0][0][0] * M[1][1][0] - c_abs2(M[0][1])
    return d1 > 0 and d2 > 0


def c_is_hpd_3x3(M):
    for i in range(3):
        if M[i][i][1] != 0:
            return False
        for j in range(i + 1, 3):
            if c_conj(M[i][j]) != M[j][i]:
                return False
    d1 = M[0][0][0]
    d2 = M[0][0][0] * M[1][1][0] - c_abs2(M[0][1])
    # Exact Hermitian 3x3 determinant (purely real)
    c0 = c_sub(c_mul(M[1][1], M[2][2]), c_mul(M[1][2], M[2][1]))
    c1 = c_sub(c_mul(M[1][0], M[2][2]), c_mul(M[1][2], M[2][0]))
    c2 = c_sub(c_mul(M[1][0], M[2][1]), c_mul(M[1][1], M[2][0]))
    d3c = c_add(c_sub(c_mul(M[0][0], c0), c_mul(M[0][1], c1)), c_mul(M[0][2], c2))
    assert d3c[1] == 0
    return d1 > 0 and d2 > 0 and d3c[0] > 0


def c_eval_word(w, mats):
    n = len(next(iter(mats.values())))
    M = c_eye(n)
    for ch in w:
        M = c_mul_mat(M, mats[ch])
    return M


def c_mv(X, v):
    out = []
    for i in range(len(X)):
        acc = Z0
        for j in range(len(v)):
            acc = c_add(acc, c_mul(X[i][j], v[j]))
        out.append(acc)
    return out


def c_vnorm2(v):
    return sum((c_abs2(x) for x in v), Fraction(0))


def c_certify_op_le_one(W, O, c2):
    """Certify ||W||_op^2 < c2 < ||O||_op^2? No: certify ||W||_op^2 < c2 using HPD gap."""
    WhW = c_mul_mat(c_adj(W), W)
    gap = [
        [(c_sub((c2, Fraction(0)), WhW[i][j]) if i == j else c_sub(Z0, WhW[i][j])) for j in range(3)]
        for i in range(3)
    ]
    return c_is_hpd_3x3(gap)


def r_to_c_mat(M):
    return [[(x, Fraction(0)) for x in row] for row in M]


# ---------------------------------------------------------------------------
# Exterior compound matrix wedge^2 for 3x3 real matrices
# ---------------------------------------------------------------------------

def compound2_3x3(M):
    """Exact 2nd compound matrix (basis pairs (0,1), (0,2), (1,2))."""
    pairs = [(0, 1), (0, 2), (1, 2)]
    return [
        [
            M[r0][c0] * M[r1][c1] - M[r0][c1] * M[r1][c0]
            for (c0, c1) in pairs
        ]
        for (r0, r1) in pairs
    ]


# ---------------------------------------------------------------------------
# Extension 1: m >= 3 positive definite matrices
# ---------------------------------------------------------------------------

def check_extension_1():
    print("[1/4] Extension 1: m >= 3 positive definite matrices")

    # 1a. m = 3, p = q = r = 1 over S_2^{++}(Z): trace invariant, norm splits into 3 classes
    A = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(10)]]
    B = [[Fraction(10), Fraction(9)], [Fraction(9), Fraction(10)]]
    C = [[Fraction(10), Fraction(-9)], [Fraction(-9), Fraction(10)]]
    assert is_spd_2x2(A) and is_spd_2x2(B) and is_spd_2x2(C)
    mats = {"A": A, "B": B, "C": C}
    perms = ["ABC", "CBA", "BCA", "ACB", "CAB", "BAC"]
    trs = {w: mat_tr(eval_word(w, mats)) for w in perms}
    f2s = {w: mat_frob2(eval_word(w, mats)) for w in perms}
    assert all(t == 209 for t in trs.values())
    assert f2s["ABC"] == f2s["CBA"] == 36461
    assert f2s["BCA"] == f2s["ACB"] == 36461
    assert f2s["CAB"] == f2s["BAC"] == 2660861
    ratio_f2 = f2s["CAB"] / f2s["ABC"]
    assert ratio_f2 > Fraction(7297, 100)
    # Exact operator-norm certification in 2x2: since |det(CAB)| = |det(ABC)| = 3610,
    # ||CAB||_op^2 / ||ABC||_op^2 > 72 too! Let's certify directly via Rayleigh/trace:
    # ||M||_op^2 >= ||M||_F^2 / 2 and ||M||_op^2 <= ||M||_F^2!
    # Even tighter using 2x2 exact identity s_1^2 = (F2 + sqrt(F2^2 - 4 D^2)) / 2:
    D = det2(A) * det2(B) * det2(C)
    assert D == 3610
    op2_abc_hi = f2s["ABC"]  # upper bound ||ABC||_op^2 <= ||ABC||_F^2 = 36461
    op2_cab_lo = f2s["CAB"] - 100  # since s_2^2 = D^2 / s_1^2 < 100 (as 3610^2 / 2660761 < 5)
    assert D * D < 100 * op2_cab_lo
    # Check ||CAB||_op^2 > op2_cab_lo:
    # For s_1^2 + s_2^2 = F2 and s_1^2 s_2^2 = D^2, if s_1^2 <= op2_cab_lo then s_2^2 >= D^2/op2_cab_lo,
    # wait we want s_2^2 < 100, i.e. s_1^2 > F2 - 100: since s_1^2 >= F2/2 > D^2/100, s_2^2 = D^2/s_1^2 < 100!
    assert f2s["CAB"] * 100 > 2 * D * D
    assert op2_cab_lo > 72 * op2_abc_hi
    print(
        f"  1a. m=3, p=q=r=1 (S_2++): all 6 tr = 209; ||CAB||_F^2 / ||ABC||_F^2 = "
        f"{f2s['CAB']}/{f2s['ABC']} > {fmt_dec(ratio_f2, 4)} (> 72), ||CAB||_op^2/||ABC||_op^2 > 72  [OK]"
    )

    # 1b. m = 3, p = q = r = 1 over H_2^{++}(Q[i]): Im tr(ABC) = -1 != 0
    Ah = [[(Fraction(2), Fraction(0)), Z0], [Z0, (Fraction(1), Fraction(0))]]
    Bh = [[(Fraction(2), Fraction(0)), (Fraction(1), Fraction(0))],
          [(Fraction(1), Fraction(0)), (Fraction(2), Fraction(0))]]
    Ch = [[(Fraction(2), Fraction(0)), (Fraction(0), Fraction(1))],
          [(Fraction(0), Fraction(-1)), (Fraction(2), Fraction(0))]]
    assert c_is_hpd_2x2(Ah) and c_is_hpd_2x2(Bh) and c_is_hpd_2x2(Ch)
    mh = {"A": Ah, "B": Bh, "C": Ch}
    t_abc = c_tr(c_eval_word("ABC", mh))
    t_cba = c_tr(c_eval_word("CBA", mh))
    assert t_abc == (Fraction(12), Fraction(-1))
    assert t_cba == (Fraction(12), Fraction(1))
    for w in perms:
        tw = c_tr(c_eval_word(w, mh))
        assert tw[0] == 12 and c_abs2(tw) == 145
        assert tw[1] in (Fraction(-1), Fraction(1))
    print(
        f"  1b. m=3, p=q=r=1 (H_2++): tr(ABC) = 12 - i, tr(CBA) = 12 + i, "
        f"Re tr = 12, |tr|^2 = 145 for all 6 perms  [OK]"
    )

    # 1c. m = 3 negative trace over S_2^{++}(Q)
    v1 = (Fraction(1), Fraction(0))
    v2 = (Fraction(1), Fraction(1))
    v3 = (Fraction(-1), Fraction(2))
    eps = Fraction(1, 10)
    def rank1_plus_eps(v):
        return [[v[0] * v[0] + eps, v[0] * v[1]], [v[1] * v[0], v[1] * v[1] + eps]]
    An, Bn, Cn = rank1_plus_eps(v1), rank1_plus_eps(v2), rank1_plus_eps(v3)
    assert is_spd_2x2(An) and is_spd_2x2(Bn) and is_spd_2x2(Cn)
    mn = {"A": An, "B": Bn, "C": Cn}
    tr_abc = mat_tr(eval_word("ABC", mn))
    tr_a2b2c2 = mat_tr(eval_word("AABBCC", mn))
    assert tr_abc == Fraction(-309, 500) and tr_abc < 0
    assert tr_a2b2c2 == Fraction(-6760819, 500000) and tr_a2b2c2 < 0
    print(
        f"  1c. m=3 negative trace (S_2++): tr(ABC) = {tr_abc} < 0, "
        f"tr(A^2 B^2 C^2) = {tr_a2b2c2} < 0  [OK]"
    )

    # 1d. m = 3, p = q = r = 2 over S_2^{++}(Z): single triple refutes periodic, palindrome, trace
    A2 = [[Fraction(5), Fraction(1)], [Fraction(1), Fraction(1)]]
    B2 = [[Fraction(4), Fraction(2)], [Fraction(2), Fraction(5)]]
    C2 = [[Fraction(5), Fraction(-4)], [Fraction(-4), Fraction(5)]]
    assert is_spd_2x2(A2) and is_spd_2x2(B2) and is_spd_2x2(C2)
    assert det2(A2) == 4 and det2(B2) == 16 and det2(C2) == 9
    m2 = {"A": A2, "B": B2, "C": C2}
    ordered = ["AABBCC", "BBCCAA", "CCAABB", "CCBBAA", "AACCBB", "BBAACC"]
    for ow in ordered:
        assert mat_tr(eval_word(ow, m2)) == 634
    f_o = mat_frob2(eval_word("AABBCC", m2))
    assert f_o == 1829320
    assert mat_frob2(eval_word("CCAABB", m2)) == 1474759240
    expected_1d = [
        ("ABCABC", 2569, 6773434),
        ("ABCCBA", 2794, 7142884),
        ("ABACBC", 6665, 157032122),
    ]
    for w, exp_tr, exp_f2 in expected_1d:
        M = eval_word(w, m2)
        tw = mat_tr(M)
        fw = mat_frob2(M)
        assert tw == exp_tr and fw == exp_f2
        assert tw > 634 and fw > f_o
        # Since all words have identical determinant (4*16*9)^2 = 576^2 = 331776,
        # fw > f_o implies strict inequality in ALL unitarily invariant norms in 2x2!
        assert det2(M) == det2(eval_word("AABBCC", m2))
    print(
        f"  1d. m=3, p=q=r=2 (S_2++): all 6 ordered tr = 634, ||A^2B^2C^2||_F^2 = {f_o}; "
        f"(ABC)^2: tr=2569, F^2=6773434; ABCCBA: tr=2794, F^2=7142884; "
        f"ABACBC: tr=6665, F^2=157032122  [OK]"
    )

    # 1e. Order-independent failure in S_3^{++}(Q): A^2 B A B C^2 beats ALL 6 ordered products
    A3, B3 = drury_pair(Fraction(1, 50), Fraction(1, 10), Fraction(1, 1000))
    C3 = mat_eye(3)
    assert is_spd_3x3(A3) and is_spd_3x3(B3) and is_spd_3x3(C3)
    m3 = {"A": A3, "B": B3, "C": C3}
    W3 = eval_word("AABABCC", m3)
    v3 = [Fraction(0), Fraction(1), Fraction(1)]
    # All 6 orderings of (A^3, B^2, C^2) give either A^3 B^2 or B^2 A^3 = (A^3 B^2)^T,
    # which share the exact same operator norm.
    # Explicit exact 6 permutations of the 3 blocks (A^3, B^2, C^2)
    ord_blocks = [
        "AAABBCC", "AAACCBB", "BBAAACC",
        "BBCCAAA", "CCAAABB", "CCBBAAA",
    ]
    for ow in ord_blocks:
        Ow = eval_word(ow, m3)
        certify_op_ratio_gt(W3, Ow, v3, 102, 100)
    print(
        "  1e. m=3, deg=(3,2,2) (S_3++): A^2BABC^2 beats ALL 6 ordered products "
        "by factor > 1.02 (exact Sylvester + Rayleigh)  [OK]"
    )

    # 1f. Distinct rational witness for degree (2, 2, 2) in S_3^{++}(Q):
    #     A^2 C B C B beats ALL 6 ordered products by factor > 1.37
    Ad = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1, 4), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1, 1000)],
    ]
    Bd = [
        [Fraction(54, 1000), Fraction(48, 1000), Fraction(-48, 1000)],
        [Fraction(48, 1000), Fraction(1051, 1000), Fraction(949, 1000)],
        [Fraction(-48, 1000), Fraction(949, 1000), Fraction(1051, 1000)],
    ]
    Cd = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1, 4), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1, 500)],
    ]
    assert Ad != Bd and Bd != Cd and Ad != Cd
    assert is_spd_3x3(Ad) and is_spd_3x3(Bd) and is_spd_3x3(Cd)
    md = {"A": Ad, "B": Bd, "C": Cd}
    Wd = eval_word("AACBCB", md)
    vd = [Fraction(0), Fraction(1), Fraction(1)]
    ord_222 = [
        "AABBCC", "AACCBB", "BBAACC",
        "BBCCAA", "CCAABB", "CCBBAA",
    ]
    for ow in ord_222:
        certify_op_ratio_gt(Wd, eval_word(ow, md), vd, 137, 100)
    print(
        "  1f. m=3, deg=(2,2,2) (distinct S_3++): A^2CBCB beats ALL 6 ordered products "
        "by factor > 1.37 (exact Sylvester + Rayleigh)  [OK]"
    )


# ---------------------------------------------------------------------------
# Extension 2: Complex Hermitian PD, Schatten p, Ky Fan k, compound matrices
# ---------------------------------------------------------------------------

def check_extension_2():
    print("\n[2/4] Extension 2: Complex Hermitian PD, Schatten/Ky Fan norms, wedge^2")

    # 2a. Fixed-pair separation between operator norm and Schatten-2 / Schatten-4
    A_sep, B_sep = drury_pair(Fraction(1, 50), Fraction(1, 10), Fraction(1, 1000))
    W_sep = eval_word("AABAB", {"A": A_sep, "B": B_sep})
    O_sep = eval_word("AAABB", {"A": A_sep, "B": B_sep})
    v_sep = [Fraction(0), Fraction(1), Fraction(1)]
    certify_op_ratio_gt(W_sep, O_sep, v_sep, 102, 100)
    f2_w, f2_o = mat_frob2(W_sep), mat_frob2(O_sep)
    s4_w, s4_o = mat_schatten4_4(W_sep), mat_schatten4_4(O_sep)
    assert f2_w < f2_o and s4_w > s4_o
    assert fmt_dec(s4_w / s4_o, 4) == "1.0085"
    assert fmt_dec(f2_w / f2_o, 4) == "0.7540"
    print(
        f"  2a(i). Fixed-pair separation on A^2BAB vs A^3B^2 (eps=1/50, lam=1/10, d=10^-3): "
        f"||W||_op/||O||_op > 1.02, ||W||_4^4/||O||_4^4 ~= {fmt_dec(s4_w/s4_o, 4)} (trunc.) > 1, "
        f"||W||_F^2/||O||_F^2 ~= {fmt_dec(f2_w/f2_o, 4)} (trunc.) < 1  [OK]"
    )

    # Tighter point: ALL THREE (op, F, S_4) strictly > 1 simultaneously!
    A_big, B_big = drury_pair(Fraction(1, 500), Fraction(1, 50), Fraction(1, 100000))
    W_big = eval_word("AABAB", {"A": A_big, "B": B_big})
    O_big = eval_word("AAABB", {"A": A_big, "B": B_big})
    certify_op_ratio_gt(W_big, O_big, v_sep, 2000, 1000)
    f2_wb, f2_ob = mat_frob2(W_big), mat_frob2(O_big)
    s4_wb, s4_ob = mat_schatten4_4(W_big), mat_schatten4_4(O_big)
    assert f2_wb > f2_ob and s4_wb > s4_ob
    assert fmt_dec(f2_wb / f2_ob, 4) == "3.5103"
    assert fmt_dec(s4_wb / s4_ob, 4) == "24.4403"
    print(
        f"  2a(ii). Simultaneous blowup on A^2BAB vs A^3B^2 (eps=1/500, lam=1/50, d=10^-5): "
        f"||W||_op/||O||_op > 2.000, ||W||_F^2/||O||_F^2 ~= {fmt_dec(f2_wb/f2_ob, 4)} (trunc.) > 1, "
        f"||W||_4^4/||O||_4^4 ~= {fmt_dec(s4_wb/s4_ob, 4)} (trunc.) > 1  [OK]"
    )

    # 2b. Genuinely complex Hermitian PD matrices in H_3^{++}(Q[i])
    # Build rational unitary U = diag(1, 1, (3 + 4i)/5) * Householder-like or block rotation:
    # Block [[3/5, 4i/5, 0], [4i/5, 3/5, 0], [0, 0, 1]] is unitary:
    # (3/5)^2 + |4i/5|^2 = 1, and (3/5)*(-4i/5) + (4i/5)*(3/5) = 0!
    c35 = (Fraction(3, 5), Fraction(0))
    c45i = (Fraction(0), Fraction(4, 5))
    U = [
        [c35, c45i, Z0],
        [c45i, c35, Z0],
        [Z0, Z0, Z1],
    ]
    assert c_mul_mat(c_adj(U), U) == c_eye(3)

    # Test complex Hermitian pair (U^* A_sep U, U^* B_sep U) for A^2BAB > A^3B^2
    Ac = c_mul_mat(c_mul_mat(c_adj(U), r_to_c_mat(A_sep)), U)
    Bc = c_mul_mat(c_mul_mat(c_adj(U), r_to_c_mat(B_sep)), U)
    assert c_is_hpd_3x3(Ac) and c_is_hpd_3x3(Bc)
    # Confirm genuinely non-real off-diagonal entries
    assert Ac[0][1][1] != 0 and Bc[0][1][1] != 0
    Wc = c_eval_word("AABAB", {"A": Ac, "B": Bc})
    Oc = c_eval_word("AAABB", {"A": Ac, "B": Bc})
    vc = c_mv(c_adj(U), [(x, Fraction(0)) for x in v_sep])
    lo_sq_c = c_vnorm2(c_mv(Wc, vc)) / c_vnorm2(vc)
    t_c = Fraction(102, 100)
    c2_c = lo_sq_c / (t_c * t_c)
    OhO = c_mul_mat(c_adj(Oc), Oc)
    gap_c = [
        [(c_sub((c2_c, Fraction(0)), OhO[i][j]) if i == j else c_sub(Z0, OhO[i][j])) for j in range(3)]
        for i in range(3)
    ]
    assert c_is_hpd_3x3(gap_c)
    # Also check (D)-valid words A^2BABA <= A^4B^2 and ABA^2B <= A^3B^2 on genuinely complex HPD pair
    Ac2 = [
        [(Fraction(3), Fraction(0)), (Fraction(1), Fraction(1)), (Fraction(0), Fraction(-1))],
        [(Fraction(1), Fraction(-1)), (Fraction(4), Fraction(0)), (Fraction(1), Fraction(0))],
        [(Fraction(0), Fraction(1)), (Fraction(1), Fraction(0)), (Fraction(2), Fraction(0))],
    ]
    Bc2 = [
        [(Fraction(5), Fraction(0)), (Fraction(0), Fraction(2)), (Fraction(1), Fraction(1))],
        [(Fraction(0), Fraction(-2)), (Fraction(3), Fraction(0)), (Fraction(-1), Fraction(0))],
        [(Fraction(1), Fraction(-1)), (Fraction(-1), Fraction(0)), (Fraction(4), Fraction(0))],
    ]
    assert c_is_hpd_3x3(Ac2) and c_is_hpd_3x3(Bc2)
    for w_ok, o_ok in [("AABABA", "AAAABB"), ("ABAAB", "AAABB"), ("ABA", "AAB")]:
        Wk = c_eval_word(w_ok, {"A": Ac2, "B": Bc2})
        Ok = c_eval_word(o_ok, {"A": Ac2, "B": Bc2})
        assert c_frob2(Wk) <= c_frob2(Ok)
        assert c_schatten4_4(Wk) <= c_schatten4_4(Ok)
    print(
        "  2b. Complex H_3^{++}(Q[i]): rational unitary conjugation certifies A^2BAB > A^3B^2 "
        "(> 1.02); (D)-valid words satisfy ||W||_F <= ||O||_F and ||W||_4 <= ||O||_4  [OK]"
    )

    # 2c. Exact compound matrix wedge^2 homomorphism & log-majorization check
    A_w = [
        [Fraction(3), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(4), Fraction(1)],
        [Fraction(0), Fraction(1), Fraction(2)],
    ]
    B_w = [
        [Fraction(5), Fraction(2), Fraction(1)],
        [Fraction(2), Fraction(3), Fraction(-1)],
        [Fraction(1), Fraction(-1), Fraction(4)],
    ]
    assert is_spd_3x3(A_w) and is_spd_3x3(B_w)
    cA, cB = compound2_3x3(A_w), compound2_3x3(B_w)
    assert is_spd_3x3(cA) and is_spd_3x3(cB)
    w_aba = eval_word("ABA", {"A": A_w, "B": B_w})
    w_aab = eval_word("AAB", {"A": A_w, "B": B_w})
    cw_aba = eval_word("ABA", {"A": cA, "B": cB})
    cw_aab = eval_word("AAB", {"A": cA, "B": cB})
    assert compound2_3x3(w_aba) == cw_aba
    assert compound2_3x3(w_aab) == cw_aab
    assert mat_frob2(cw_aba) <= mat_frob2(cw_aab)
    assert mat_schatten4_4(cw_aba) <= mat_schatten4_4(cw_aab)
    print(
        "  2c. Compound matrix wedge^2: exact homomorphism verified on ABA and A^2B; "
        "||wedge^2(ABA)||_F^2 <= ||wedge^2(A^2B)||_F^2  [OK]"
    )

    # 2d. Failure of naive Cordes |||X^s Y^s||| <= |||XY|||^s for p < inf and Ky Fan k >= 2
    # General witness: for any k >= 2 and n >= k, X = Y = I_n and 0 < s < 1.
    # For Schatten p < inf: ||I_n||_p = n^{1/p} > n^{s/p} = ||I_n||_p^s.
    # For Ky Fan k: ||I_n||_(k) = k > k^s = ||I_n||_(k)^s.
    for k in (2, 3, 4):
        Ik = mat_eye(k)
        f2_lhs = mat_frob2(Ik)  # ||I_k||_F^2 = k
        f2_rhs_sq = mat_frob2(Ik)  # (||I_k||_F^{1/2})^4 = k
        assert f2_lhs * f2_lhs > f2_rhs_sq  # k^2 > k
        kf_lhs = Fraction(k)
        kf_rhs_sq = Fraction(k)
        assert kf_lhs * kf_lhs > kf_rhs_sq  # k^2 > k
    print(
        "  2d. Naive Cordes fails for p < inf and Ky Fan k >= 2: "
        "X = Y = I_n (n >= k), s = 1/2 gives ||I_n||_F^4 = n^2 > n and ||I_n||_(k)^2 = k^2 > k (k=2,3,4)  [OK]"
    )


# ---------------------------------------------------------------------------
# Extension 3: Quantitative exact 2x2 extremal ratios in condition number kappa
# ---------------------------------------------------------------------------

def phi_ab(k1, k2):
    """Return exact (P, Q, D) such that Phi(k1, k2) = (P + sqrt(Q)) / D."""
    a = (k1 + 1) * (k2 + 1)
    b = (k1 + k2) * (k1 * k2 + 1) + 2 * k1 * k2
    disc = b * b - 2 * k1 * k2 * a * a
    exp_disc = (k1 * k1 + k2 * k2) * (k1 * k1 * k2 * k2 + 1)
    assert disc == exp_disc
    # Check endpoint identity: b = a*(k1*k2+1) - (k1^2*k2^2+1)
    assert b == a * (k1 * k2 + 1) - (k1 * k1 * k2 * k2 + 1)
    vmin = k1 * k1 + k2 * k2
    vmax = k1 * k1 * k2 * k2 + 1
    assert vmin * vmin <= disc <= vmax * vmax
    return 2 * b, 4 * disc, a * a


def check_extension_3():
    print("\n[3/4] Extension 3: Quantitative exact 2x2 extremal ratios")

    # 3a. Exact algebraic identity & Cayley-Hamilton verification across grid
    for k1 in (Fraction(1), Fraction(3, 2), Fraction(2), Fraction(3), Fraction(5), Fraction(10)):
        for k2 in (Fraction(1), Fraction(2), Fraction(4), Fraction(7), Fraction(10)):
            phi_ab(k1, k2)
    # Test exact Cayley-Hamilton identity with Pythagorean rotation (c, s) = ((m^2-n^2)/(m^2+n^2), 2mn/(m^2+n^2))
    for k1, k2 in [(Fraction(3), Fraction(2)), (Fraction(10), Fraction(10)), (Fraction(5), Fraction(7))]:
        m, n = 5, 2
        c = Fraction(m * m - n * n, m * m + n * n)
        s = Fraction(2 * m * n, m * m + n * n)
        assert c * c + s * s == 1
        A = [[k1, Fraction(0)], [Fraction(0), Fraction(1)]]
        R = [[c, -s], [s, c]]
        D2 = [[k2, Fraction(0)], [Fraction(0), Fraction(1)]]
        B = mat_mul(mat_mul(R, D2), mat_T(R))
        assert is_spd_2x2(A) and is_spd_2x2(B)
        AB = mat_mul(A, B)
        ABAB = mat_mul(AB, AB)
        A2B2 = mat_mul(mat_mul(A, A), mat_mul(B, B))
        a = (k1 + 1) * (k2 + 1)
        b = (k1 + k2) * (k1 * k2 + 1) + 2 * k1 * k2
        u = mat_tr(AB)
        assert mat_tr(ABAB) == u * u - 2 * k1 * k2
        assert mat_tr(A2B2) == a * u - b
    print("  3a. Exact Phi(k1, k2) algebraic, endpoint, and Cayley-Hamilton identities verified  [OK]")

    # 3b. Exact rational Pythagorean-rotation tightness for tr(ABAB)/tr(A^2B^2) and ||ABA||_F^2/||A^2B||_F^2
    # Generate dense rational rotations (c, s) with c^2 + s^2 = 1
    pyth = []
    for m in range(2, 60):
        for n in range(1, m):
            if math.gcd(m, n) == 1:
                den = m * m + n * n
                pyth.append((Fraction(m * m - n * n, den), Fraction(2 * m * n, den)))
                pyth.append((Fraction(2 * m * n, den), Fraction(m * m - n * n, den)))

    print("  3b. Exact rational tightness over Pythagorean rotations (zero floats; 6-dec. truncated):")
    expected_table3 = {
        2: ("0.979306", "0.979306", "0.942715", "0.942718"),
        3: ("0.909521", "0.909521", "0.807900", "0.807900"),
        5: ("0.751416", "0.751418", "0.593112", "0.593112"),
        10: ("0.496453", "0.496453", "0.344495", "0.344495"),
        20: ("0.289526", "0.289527", "0.185590", "0.185595"),
        50: ("0.127675", "0.127676", "0.077639", "0.077639"),
    }
    for k in (2, 3, 5, 10, 20, 50):
        kf = Fraction(k)
        # tr(ABAB) / tr(A^2 B^2) >= Phi(k, k)
        P, Q, D = phi_ab(kf, kf)
        sq_lo, sq_hi = isqrt_frac_bounds(Q, 12)
        phi_lo = (P + sq_lo) / D
        phi_hi = (P + sq_hi) / D
        # Finite consistency checks (weaker than the proved sharp constant 4 + 2*sqrt(2)):
        # k * Phi_hi < 7 and 6.828 * k^3 / (k + 1)^4 <= Phi_lo.
        assert phi_hi * kf < 7
        env_lo = Fraction(6828, 1000) * (kf ** 3) / ((kf + 1) ** 4)
        assert phi_lo >= env_lo, (k, phi_lo, env_lo)

        # Find best Pythagorean angle minimizing tr(ABAB)/tr(A^2 B^2)
        best_tr = Fraction(2)
        for c, s in pyth:
            x = s * s
            u = kf * kf + 1 - (kf - 1) * (kf - 1) * x
            r = (u * u - 2 * kf * kf) / (kf ** 4 + 1 - (kf * kf - 1) ** 2 * x)
            assert phi_lo <= r <= 1
            if r < best_tr:
                best_tr = r
        gap_tr = best_tr - phi_lo
        assert gap_tr < Fraction(5, 10**6), (k, gap_tr)

        # Also check ||ABA||_F^2 / ||A^2 B||_F^2 >= Phi(k^2, k)
        P2, Q2, D2 = phi_ab(kf * kf, kf)
        sq2_lo, sq2_hi = isqrt_frac_bounds(Q2, 12)
        phi2_lo = (P2 + sq2_lo) / D2
        phi2_hi = (P2 + sq2_hi) / D2
        assert phi2_hi * kf < 5
        best_f2 = Fraction(2)
        for c, s in pyth:
            x = s * s
            u = kf ** 3 + 1 - (kf * kf - 1) * (kf - 1) * x
            r = (u * u - 2 * kf ** 3) / (kf ** 6 + 1 - (kf ** 4 - 1) * (kf * kf - 1) * x)
            assert phi2_lo <= r <= 1
            if r < best_f2:
                best_f2 = r
        gap_f2 = best_f2 - phi2_lo
        assert gap_f2 < Fraction(5, 10**6), (k, gap_f2)
        # Also verify the exact matrix identity ||ABA||_F^2 == tr((A^2 B)^2) on one sample
        c0, s0 = pyth[0]
        A = [[kf, Fraction(0)], [Fraction(0), Fraction(1)]]
        R = [[c0, -s0], [s0, c0]]
        B = mat_mul(mat_mul(R, A), mat_T(R))
        ABA = mat_mul(mat_mul(A, B), A)
        A2B = mat_mul(mat_mul(A, A), B)
        assert mat_frob2(ABA) == mat_tr(mat_mul(A2B, A2B))
        assert mat_frob2(A2B) == mat_tr(mat_mul(mat_pow(A, 4), mat_mul(B, B)))
        assert (
            fmt_dec(phi_lo, 6),
            fmt_dec(best_tr, 6),
            fmt_dec(phi2_lo, 6),
            fmt_dec(best_f2, 6),
        ) == expected_table3[k], f"Table 3 mismatch at k={k}"

        print(
            f"      k={k:2d}: Phi(k,k)~={fmt_dec(phi_lo, 6)} (best rat~={fmt_dec(best_tr, 6)}, gap<={fmt_dec_ceil(gap_tr, 6)}); "
            f"Phi(k^2,k)~={fmt_dec(phi2_lo, 6)} (best rat~={fmt_dec(best_f2, 6)}, gap<={fmt_dec_ceil(gap_f2, 6)})"
        )

    # 3c. Verify exact 2x2 unitarily-invariant norm equivalence for equal determinant
    # For M1 = A^2 B A B, M2 = A^3 B^2 on 2x2 SPD pair:
    A = [[Fraction(5), Fraction(1)], [Fraction(1), Fraction(1)]]
    B = [[Fraction(4), Fraction(2)], [Fraction(2), Fraction(5)]]
    W = eval_word("AABAB", {"A": A, "B": B})
    O = eval_word("AAABB", {"A": A, "B": B})
    assert det2(W) == det2(O)
    assert mat_frob2(W) <= mat_frob2(O)
    # Check sum of squared singular values = frob2, product = det^2, hence
    # (s1+s2)^2 = F^2 + 2|det| and (s1-s2)^2 = F^2 - 2|det|
    D = abs(det2(W))
    assert mat_frob2(W) >= 2 * D and mat_frob2(O) >= 2 * D
    print("  3c. Finite consistency check of 2x2 equal-determinant norm identity (one pair)  [OK]")


def check_table1_and_peeling():
    print("\n[4/4] Table 1 exact target certifications & independent left-peeling check")

    # 4a. Direct exact rational target-based Sylvester certification for ALL 13 Table 1 thresholds
    #     Certifies strictly ||W||_op / ||O||_op > t_num / t_den with ZERO rounding ambiguity.
    table1_certs = [
        ("A^2BAB",     [(0, 2), (1, 1), (0, 1), (1, 1)],                 False, Fraction(1, 50),    Fraction(1, 10),   Fraction(1, 10**3), [18, 82, 54],  10682, 10000),
        ("A^3BAB",     [(0, 3), (1, 1), (0, 1), (1, 1)],                 False, Fraction(1, 20),    Fraction(1, 4),    Fraction(1, 10**3), [18, 84, 51],  14412, 10000),
        ("A^2BAB^2",   [(0, 2), (1, 1), (0, 1), (1, 2)],                 False, Fraction(1, 5),     Fraction(1, 3),    Fraction(1, 10**3), [14, 82, 55],  11034, 10000),
        ("A^4BAB",     [(0, 4), (1, 1), (0, 1), (1, 1)],                 False, Fraction(1, 20),    Fraction(1, 3),    Fraction(1, 10**3), [15, 82, 55],  18568, 10000),
        ("A^3BA^2B",   [(0, 3), (1, 1), (0, 2), (1, 1)],                 False, Fraction(1, 500),   Fraction(1, 10),   Fraction(1, 10**4), [17, 81, 56],  10634, 10000),
        ("A^3BABA",    [(0, 3), (1, 1), (0, 1), (1, 1), (0, 1)],         False, Fraction(1, 5000),  Fraction(1, 30),   Fraction(1, 10**6), [18, 98, 0],   11023, 10000),
        ("A^3BAB^2",   [(0, 3), (1, 1), (0, 1), (1, 2)],                 False, Fraction(1, 5),     Fraction(1, 3),    Fraction(1, 10**3), [16, 84, 52],  15935, 10000),
        ("A^3B^2AB",   [(0, 3), (1, 2), (0, 1), (1, 1)],                 False, Fraction(1, 200),   Fraction(1, 40),   Fraction(1, 10**3), [32, 77, 55],  11706, 10000),
        ("A^2BA^2B^2", [(0, 2), (1, 1), (0, 2), (1, 2)],                 False, Fraction(1, 20),    Fraction(1, 8),    Fraction(1, 10**3), [17, 84, 51],  12022, 10000),
        ("A^2BABAB",   [(0, 2), (1, 1), (0, 1), (1, 1), (0, 1), (1, 1)], False, Fraction(1, 50),    Fraction(1, 15),   Fraction(1, 10**3), [10, 78, 62],  12857, 10000),
        ("A^2BAB^2A",  [(0, 2), (1, 1), (0, 1), (1, 2), (0, 1)],         False, Fraction(1, 50),    Fraction(1, 15),   Fraction(1, 10**3), [18, 98, 1],   13430, 10000),
        ("ABA^2BAB",   [(0, 1), (1, 1), (0, 2), (1, 1), (0, 1), (1, 1)], False, Fraction(1, 50000), Fraction(1, 3000), Fraction(1, 10**8), [4, 75, 66],   15321, 10000),
        ("ABAB^3A",    [(0, 1), (1, 1), (0, 1), (1, 3), (0, 1)],         True,  Fraction(1, 5000),  Fraction(1, 500),  Fraction(1, 10**5), [68, 63, -38], 14629, 10000),
    ]
    assert len(table1_certs) == 13
    for name, blocks, swap, eps, lam, delta, iv, t_num, t_den in table1_certs:
        M1, M2 = drury_pair(eps, lam, delta)
        A, B = (M2, M1) if swap else (M1, M2)
        assert is_spd_3x3(A) and is_spd_3x3(B)
        p = sum(k for c, k in blocks if c == 0)
        q = sum(k for c, k in blocks if c == 1)
        w_str = "".join(("A" if c == 0 else "B") * k for c, k in blocks)
        W = eval_word(w_str, {"A": A, "B": B})
        O = mat_mul(mat_pow(A, p), mat_pow(B, q))
        v = [Fraction(x) for x in iv]
        certify_op_ratio_gt(W, O, v, t_num, t_den)
    print("  4a. All 13 printed Table 1 thresholds certified directly via exact Sylvester test  [OK]")

    # 4b. Independent Boolean comparison of (D), (MIS <= 1), and left peeling for ALL canonical words L <= 12
    def canonical_word(w):
        rev = w[::-1]
        sw = tuple(1 - x for x in w)
        return min(w, rev, sw, sw[::-1])

    def block_repr(w):
        blocks = []
        cur, cnt = w[0], Fraction(1)
        for x in w[1:]:
            if x == cur:
                cnt += 1
            else:
                blocks.append((cur, cnt))
                cur, cnt = x, Fraction(1)
        blocks.append((cur, cnt))
        return blocks

    def satisfies_D(blocks):
        p = sum((k for c, k in blocks if c == 0), Fraction(0))
        q = sum((k for c, k in blocks if c == 1), Fraction(0))
        if p == 0 or q == 0:
            return True
        D = Fraction(0)
        for idx, (c, k) in enumerate(blocks, start=1):
            w = k / p if c == 0 else k / q
            D += w if (idx % 2 == 1) else -w
            if idx % 2 == 1 and D < 0:
                return False
            if idx % 2 == 0 and D > 0:
                return False
        assert D == 0
        return True

    def mis_le_one(blocks):
        p = sum((k for c, k in blocks if c == 0), Fraction(0))
        q = sum((k for c, k in blocks if c == 1), Fraction(0))
        if p == 0 or q == 0:
            return True
        ws = [k / p if c == 0 else k / q for c, k in blocks]
        dp0, dp1 = Fraction(0), Fraction(0)
        for w in ws:
            dp0, dp1 = max(dp0, dp1), dp0 + w
        return max(dp0, dp1) <= 1

    def left_peeling_ok(blocks):
        """Independent Boolean peeling predicate (does NOT call satisfies_D)."""
        p = sum((k for c, k in blocks if c == 0), Fraction(0))
        q = sum((k for c, k in blocks if c == 1), Fraction(0))
        if p == 0 or q == 0:
            return True
        ws = [k / p if c == 0 else k / q for c, k in blocks]
        while len(ws) > 3:
            if ws[0] > ws[1]:
                return False
            theta = ws[0]
            if theta == ws[1]:
                ws = [x / (1 - theta) for x in ws[2:]]
            else:
                ws = [(ws[1] - ws[0]) / (1 - theta)] + [x / (1 - theta) for x in ws[2:]]
        return True

    total_checked = 0
    for L in range(3, 13):
        seen = set()
        for w in itertools.product((0, 1), repeat=L):
            if len(block_repr(w)) >= 3:
                seen.add(canonical_word(w))
        for w in seen:
            br = block_repr(w)
            b_d = satisfies_D(br)
            b_m = mis_le_one(br)
            b_p = left_peeling_ok(br)
            assert b_d == b_m == b_p, f"Mismatch on {w}: D={b_d}, MIS={b_m}, peel={b_p}"
            total_checked += 1
    print(f"  4b. Independent Boolean (D) == (MIS<=1) == left_peeling_ok on {total_checked} canonical words (L=3..12)  [OK]")


def main():
    t0 = time.perf_counter_ns()
    print("=== OPEN-075 Exact Zero-Float Extension Verification ===\n")
    check_extension_1()
    check_extension_2()
    check_extension_3()
    check_table1_and_peeling()
    ms = (time.perf_counter_ns() - t0) // 1_000_000
    print(f"\nALL EXTENSION CHECKS PASSED (exit 0) in {ms} ms (zero float operations).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
