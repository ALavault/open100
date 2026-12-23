#!/usr/bin/env python3
"""Exact integer/rational verification for OPEN-012 (DISPROVED).

Verifies:
1. Exact agreement between Jacobi-Trudi, brute-force SYT enumeration, and the
   2-row closed-form formula W_{(a+b+c,a+b)/(a)}(t).
2. Minimal counterexample lambda/mu = (15,9)/(7) of size n=17 via:
   - exact 2-row SYT DP,
   - exact Jacobi-Trudi generating function,
   - exact 2-row closed-form formula,
   - 3-line rational Turan violation at t = -3/7,
   - exact integer Sturm sequence (deg=7, exactly 5 distinct real roots, squarefree),
   - strict ultra-log-concavity (all 6 Newton inequalities hold),
   - 4-element symmetry orbit under conjugation and 180-degree rotation.
3. All counterexamples at n=18 (5 orbits) and n=19 (8 orbits) found by the
   exhaustive exact GMP Sturm sweep on lst52.
4. Complete zero-float proof that W_{(2m-1,m)/(m-1)}(t) (2-row ribbons, b=1)
   is NOT real-rooted for EVERY integer m >= 11.
5. Complete zero-float proof that W_{(2m-2,m)/(m-2)}(t) (b=2 skew shapes)
   is NOT real-rooted for EVERY integer m >= 9.
6. Verification of the b=1 closed-form boundary (p=7, q=20 fails).
"""

if not __debug__:
    raise SystemExit("Run without -O so all assertions execute.")

from collections import defaultdict
from fractions import Fraction
from math import comb, factorial, gcd


def poly_strip(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def poly_deriv(p):
    return [i * p[i] for i in range(1, len(p))]


def poly_prim(p):
    p = poly_strip(p)
    if not p:
        return []
    g = 0
    for c in p:
        g = gcd(g, abs(c))
    return [c // g for c in p]


def pseudo_neg_rem(a, b):
    """Return a positive-scalar-multiple of -(a mod b), made primitive."""
    a = list(a)
    db = len(b) - 1
    lb = b[-1]
    assert lb != 0
    mul = abs(lb)
    while len(a) - 1 >= db:
        da = len(a) - 1
        la = a[-1]
        if la != 0:
            sf = la if lb > 0 else -la
            for i in range(da):
                a[i] *= mul
            a[da] = 0
            for i in range(db):
                a[da - db + i] -= sf * b[i]
        a = poly_strip(a)
        if not a:
            break
    return poly_prim([-c for c in a])


def sturm_count_real(p):
    """Return (deg, num_distinct_real_roots, is_squarefree) for the reduced
    polynomial p_hat(t) = t^{-nu(p)} p(t) obtained by stripping factors of t."""
    while p and p[0] == 0:
        p = p[1:]
    p0 = poly_prim(p)
    d = len(p0) - 1
    if d <= 1:
        return d, d, True
    p1 = poly_prim(poly_deriv(p0))
    seq = [p0, p1]
    while len(seq[-1]) > 1:
        r = pseudo_neg_rem(seq[-2], seq[-1])
        if not r:
            break
        seq.append(r)
    sqfree = len(seq[-1]) == 1

    def sign_changes(signs):
        prev = 0
        ch = 0
        for s in signs:
            if s == 0:
                continue
            if prev != 0 and s != prev:
                ch += 1
            prev = s
        return ch

    s_pos = [1 if f[-1] > 0 else -1 for f in seq]
    s_neg = [(-s if (len(f) - 1) % 2 == 1 else s) for f, s in zip(seq, s_pos)]
    return d, sign_changes(s_neg) - sign_changes(s_pos), sqfree


def eval_poly_frac(p, x):
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def turan_int_sign(coeffs, num, den):
    """Exact integer sign of P'(x)^2 - P(x)P''(x) at x = num/den (den > 0)."""
    assert den > 0
    d = len(coeffs) - 1
    pnum = [1] * (d + 1)
    pden = [1] * (d + 1)
    for k in range(1, d + 1):
        pnum[k] = pnum[k - 1] * num
        pden[k] = pden[k - 1] * den
    v0 = v1 = v2 = 0
    for k in range(d + 1):
        ck = coeffs[k]
        v0 += ck * pnum[k] * pden[d - k]
        if k >= 1:
            v1 += k * ck * pnum[k - 1] * pden[d - k + 1]
        if k >= 2:
            v2 += k * (k - 1) * ck * pnum[k - 2] * pden[d - k + 2]
    return v1 * v1 - v0 * v2


def det_fraction(M):
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for i in range(n):
        piv = None
        for r in range(i, n):
            if A[r][i] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = -det
        pi = A[i][i]
        det *= pi
        for r in range(i + 1, n):
            if A[r][i] != 0:
                f = A[r][i] / pi
                for c in range(i + 1, n):
                    A[r][c] -= f * A[i][c]
    return det


def s_skew_1m(lam, mu, m):
    l = len(lam)
    mu_p = list(mu) + [0] * (l - len(mu))
    M = []
    for i in range(l):
        row = []
        for j in range(l):
            k = lam[i] - mu_p[j] - i + j
            row.append(0 if k < 0 else comb(m - 1 + k, k))
        M.append(row)
    val = det_fraction(M)
    assert val.denominator == 1
    return val.numerator


def W_skew_jt(lam, mu):
    l = len(lam)
    mu_p = list(mu) + [0] * (l - len(mu))
    n = sum(lam[i] - mu_p[i] for i in range(l))
    vals = [s_skew_1m(lam, mu, m + 1) for m in range(n + 1)]
    out = [
        sum((-1) ** (k - j) * comb(n + 1, k - j) * vals[j] for j in range(k + 1))
        for k in range(n)
    ]
    assert sum((-1) ** (n - j) * comb(n + 1, n - j) * vals[j] for j in range(n + 1)) == 0
    return out


def W_skew_brute(lam, mu):
    l = len(lam)
    mu_p = list(mu) + [0] * (l - len(mu))
    cells = [(r, c) for r in range(l) for c in range(mu_p[r], lam[r])]
    cell_set = set(cells)
    n = len(cells)
    counts = [0] * n

    def bt(k, filled, pos):
        if k == n + 1:
            des = sum(1 for i in range(1, n) if pos[i + 1][0] > pos[i][0])
            counts[des] += 1
            return
        for cell in cells:
            if cell in filled:
                continue
            r, c = cell
            if (r - 1, c) in cell_set and (r - 1, c) not in filled:
                continue
            if (r, c - 1) in cell_set and (r, c - 1) not in filled:
                continue
            filled.add(cell)
            pos[k] = cell
            bt(k + 1, filled, pos)
            filled.remove(cell)

    bt(1, set(), {})
    return counts


def W_2row_dp(lam1, lam2, mu1):
    """Exact SYT descent distribution DP for 2-row skew shape (lam1, lam2)/(mu1)."""
    w0 = lam1 - mu1
    w1 = lam2
    n = w0 + w1
    dp = defaultdict(int)
    if w0 > 0:
        dp[(1, 0, 0, 0)] = 1
    if mu1 > 0 and w1 > 0:
        dp[(0, 1, 1, 0)] = 1
    for _ in range(2, n + 1):
        ndp = defaultdict(int)
        for (i, j, last, d), cnt in dp.items():
            if i < w0:
                ndp[(i + 1, j, 0, d)] += cnt
            if j < w1 and (j < mu1 or j - mu1 < i):
                ndp[(i, j + 1, 1, d + (1 if last == 0 else 0))] += cnt
        dp = ndp
    counts = [0] * n
    for (i, j, _last, d), cnt in dp.items():
        if i == w0 and j == w1:
            counts[d] += cnt
    return counts


def W_2row_closed(a, b, c):
    """Closed-form W_{(a+b+c, a+b)/(a)}(t) for a >= 0, b >= 1, c >= 0."""
    assert a >= 0 and b >= 1 and c >= 0
    n = a + 2 * b + c
    out = []
    for k in range(n):
        v = comb(b + c, k) * comb(a + b, k) - comb(b - 1, k) * comb(a + b + c + 1, k)
        out.append(v)
    return out


def rot180(lam, mu):
    l = len(lam)
    mu_p = list(mu) + [0] * (l - len(mu))
    M = lam[0]
    L = tuple(M - mu_p[l - 1 - i] for i in range(l))
    Mu = tuple(M - lam[l - 1 - i] for i in range(l))
    s = Mu[-1]
    L = tuple(x - s for x in L)
    Mu = tuple(x - s for x in Mu)
    while Mu and Mu[-1] == 0:
        Mu = Mu[:-1]
    return L, Mu


def conj(lam, mu):
    l = len(lam)
    mu_p = list(mu) + [0] * (l - len(mu))
    cols = lam[0]
    L, Mu = [], []
    for c in range(cols):
        rs = [r for r in range(l) if mu_p[r] <= c < lam[r]]
        Mu.append(rs[0])
        L.append(rs[-1] + 1)
    s = Mu[-1]
    L = tuple(x - s for x in L)
    Mu = tuple(x - s for x in Mu)
    while Mu and Mu[-1] == 0:
        Mu = Mu[:-1]
    return L, Mu


def gen_connected_skews(n):
    res = []

    def rec(rem, w, o):
        if rem == 0:
            L = [0] * len(w)
            R = [0] * len(w)
            R[0] = w[0]
            for i in range(1, len(w)):
                R[i] = L[i - 1] + o[i - 1]
                L[i] = R[i] - w[i]
            s = L[-1]
            lam = tuple(x - s for x in R)
            mu = tuple(x - s for x in L)
            while mu and mu[-1] == 0:
                mu = mu[:-1]
            res.append((lam, mu))
            return
        for nw in range(1, rem + 1):
            if not w:
                rec(rem - nw, [nw], [])
            else:
                for no in range(1, min(w[-1], nw) + 1):
                    rec(rem - nw, w + [nw], o + [no])

    rec(n, [], [])
    return res


def check_step_1_formulas():
    expected_counts = {1: 1, 2: 2, 3: 4, 4: 9, 5: 20, 6: 46, 7: 105}
    for n in range(1, 8):
        skews = gen_connected_skews(n)
        assert len(skews) == expected_counts[n]
        for lam, mu in skews:
            w_jt = W_skew_jt(lam, mu)
            w_br = W_skew_brute(lam, mu)
            assert w_jt == w_br, f"Mismatch at {lam}/{mu}: {w_jt} != {w_br}"
            if len(lam) == 2:
                mu1 = mu[0] if mu else 0
                a, b, c = mu1, lam[1] - mu1, lam[0] - lam[1]
                assert b >= 1
                assert W_2row_closed(a, b, c) == w_br
                assert W_2row_dp(lam[0], lam[1], mu1) == w_br
    # Also check disconnected example (2,1) disjoint from (1,1) -> s_{A \sqcup B}(1^m) = s_A(1^m) s_B(1^m)
    lam, mu = (3, 2, 1, 1), (1, 1)
    w_jt = W_skew_jt(lam, mu)
    w_br = W_skew_brute(lam, mu)
    assert w_jt == w_br
    for m in range(1, 8):
        assert s_skew_1m(lam, mu, m) == s_skew_1m((2, 1), (), m) * s_skew_1m((1, 1), (), m)
    print("[PASS] Step 1: Jacobi-Trudi and brute-force SYT match on all 187 connected shapes (n <= 7), plus 2-row closed form & DP on the 34 two-row shapes (+ disconnected check).")


def check_step_2_minimal_counterexample():
    lam, mu = (15, 9), (7,)
    w_dp = W_2row_dp(15, 9, 7)
    w_jt = W_skew_jt(lam, mu)
    w_cl = W_2row_closed(7, 2, 6)
    expected_full = [0, 56, 1008, 4704, 8820, 7056, 2352, 288, 9] + [0] * 8
    assert w_dp == expected_full
    assert w_jt == expected_full
    assert w_cl == expected_full

    P = [56, 1008, 4704, 8820, 7056, 2352, 288, 9]
    # Exact Sturm sequence
    d, rc, sqf = sturm_count_real(P)
    assert (d, rc, sqf) == (7, 5, True)

    # Exact rational Turan violation at t = -3/7
    P1 = poly_deriv(P)
    P2 = poly_deriv(P1)
    x = Fraction(-3, 7)
    v0 = eval_poly_frac(P, x)
    v1 = eval_poly_frac(P1, x)
    v2 = eval_poly_frac(P2, x)
    turan = v1 * v1 - v0 * v2
    assert v0 == Fraction(-403591, 7 ** 7)
    assert v1 == Fraction(-32589, 7 ** 4)
    assert v2 == Fraction(-2729562, 7 ** 4)
    assert turan == Fraction(-737345935239, 7 ** 11)
    assert turan < 0
    assert turan_int_sign(P, -3, 7) < 0

    # Strict ultra-log-concavity (all Newton inequalities hold strictly)
    for k in range(1, d):
        lhs = P[k] * P[k] * k * (d - k)
        rhs = P[k - 1] * P[k + 1] * (k + 1) * (d - k + 1)
        assert lhs > rhs

    # 4-element symmetry orbit and conjugation reversal
    s_rot = rot180(lam, mu)
    s_conj = conj(lam, mu)
    s_rc = rot180(*s_conj)
    assert s_rot == ((15, 8), (6,))
    assert s_conj == ((2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1, 1))
    assert s_rc == ((2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1))
    assert W_skew_jt(*s_rot) == expected_full
    assert W_skew_jt(*s_conj) == expected_full[::-1]
    assert W_skew_jt(*s_rc) == expected_full[::-1]
    print("[PASS] Step 2: (15,9)/(7) verified by DP, JT, closed form, Sturm (7,5,True), Turan(-3/7), Newton, and 4-orbit.")


def check_step_3_n18_n19_counterexamples():
    n18 = [
        ((16, 11), (9,), 6, 4),
        ((16, 10), (8,), 7, 5),
        ((15, 10), (7,), 7, 5),
        ((16, 9), (7,), 8, 6),
        ((15, 9), (6,), 8, 6),
    ]
    for lam, mu, exp_d, exp_rc in n18:
        w = W_2row_dp(lam[0], lam[1], mu[0])
        assert w == W_2row_closed(mu[0], lam[1] - mu[0], lam[0] - lam[1])
        d, rc, sqf = sturm_count_real(w)
        assert (d, rc, sqf) == (exp_d, exp_rc, True), f"Bad {lam}/{mu}: {(d, rc, sqf)}"

    n19 = [
        ((17, 10), (8,), 8, 6),
        ((16, 10), (7,), 8, 6),
        ((15, 10), (6,), 8, 6),
        ((17, 12), (10,), 6, 4),
        ((16, 12), (9,), 6, 4),
        ((17, 11), (9,), 7, 5),
        ((16, 11), (8,), 7, 5),
        ((15, 11), (7,), 7, 5),
    ]
    for lam, mu, exp_d, exp_rc in n19:
        w = W_2row_dp(lam[0], lam[1], mu[0])
        assert w == W_2row_closed(mu[0], lam[1] - mu[0], lam[0] - lam[1])
        d, rc, sqf = sturm_count_real(w)
        assert (d, rc, sqf) == (exp_d, exp_rc, True), f"Bad {lam}/{mu}: {(d, rc, sqf)}"

    # Spot-check Turan violation for (16,11)/(9) at -2/5 and (16,9)/(7) at -1/3
    p_16119 = poly_strip(W_2row_closed(9, 2, 5))[1:]
    assert turan_int_sign(p_16119, -2, 5) < 0
    p_1697 = poly_strip(W_2row_closed(7, 2, 7))[1:]
    assert turan_int_sign(p_1697, -1, 3) < 0
    print("[PASS] Step 3: All 5 n=18 and all 8 n=19 counterexamples certified by exact Sturm + DP + closed form.")


def check_analytic_box_bounds(u=8, K=35, M0=250):
    """Exact rational proof of g_{m,b}'(8)^2 - g_{m,b}(8)g_{m,b}''(8) < 0 for all m >= M0 (b=1,2)."""
    # Tail bound ratio check for k >= K+1 >= 10, u=8, r<=2:
    # t_{k+1,r}(8) / t_{k,r}(8) = 8*(k+1) / (k^2*(k+1-r)) <= 8*(K+2)/((K+1)^2*(K-1)) < 1/10.
    assert 80 * (K + 2) < (K + 1) ** 2 * (K - 1)

    g_lo, g_hi, h_lo, h_hi, T_hi = [], [], [], [], []
    for r in range(3):
        gs = hs = Ts = Fraction(0)
        for k in range(r, K + 1):
            fall = 1
            for j in range(r):
                fall *= (k - j)
            term = Fraction(fall * (u ** (k - r)), factorial(k + 1) ** 2)
            sgn = 1 if k % 2 == 0 else -1
            kk = k * (k + 1)
            gs += sgn * term
            hs += sgn * kk * term
            Ts += kk * kk * term
        k1 = K + 1
        fall1 = 1
        for j in range(r):
            fall1 *= (k1 - j)
        t_k1 = Fraction(k1 * k1 * (k1 + 1) * (k1 + 1) * fall1 * (u ** (k1 - r)), factorial(k1 + 1) ** 2)
        tail = Fraction(10, 9) * t_k1
        g_lo.append(gs - tail)
        g_hi.append(gs + tail)
        h_lo.append(hs - tail)
        h_hi.append(hs + tail)
        T_hi.append(Ts + tail)

    # b = 1: all m >= M0
    L0_b1 = g_lo[0] - max(Fraction(0), h_hi[0]) / M0 - T_hi[0] / (2 * M0 * M0)
    L2_b1 = g_lo[2] - max(Fraction(0), h_hi[2]) / M0 - T_hi[2] / (2 * M0 * M0)
    U1 = max(abs(g_lo[1]), abs(g_hi[1])) + max(abs(h_lo[1]), abs(h_hi[1])) / M0 + T_hi[1] / (2 * M0 * M0)
    assert L0_b1 > 0 and L2_b1 > 0 and U1 * U1 - L0_b1 * L2_b1 < 0

    # b = 2: extra term -(2m-1)/m^2 in g0 only, bounded in (-2/m, 0)
    L0_b2 = g_lo[0] - (max(Fraction(0), h_hi[0]) + 2) / M0 - T_hi[0] / (2 * M0 * M0)
    assert L0_b2 > 0 and L2_b1 > 0 and U1 * U1 - L0_b2 * L2_b1 < 0
    return L0_b1, L0_b2, L2_b1, U1


def check_step_4_infinite_families():
    # Confirm product inequality for small (k, m) sanity
    for m in range(1, 15):
        for k in range(0, 20):
            prod = Fraction(1)
            for j in range(k + 1):
                prod *= Fraction(m - j, m) ** 2
            s = Fraction(k * (k + 1), m)
            assert 1 - s <= prod <= 1 - s + s * s / 2

    # b = 1: W_{(2m-1,m)/(m-1)}(t) / t = sum_{k=1}^m C(m,k)^2 t^{k-1}
    # Verify closed form matches W_2row_closed for m = 1..15
    for m in range(1, 16):
        expected = [0] + [comb(m, k) ** 2 for k in range(1, m + 1)] + [0] * (m - 1)
        assert W_2row_closed(m - 1, 1, m - 1) == expected
    # Verify Turan violation at t = -12/m^2 for ALL 11 <= m <= 249
    for m in range(11, 250):
        P = [comb(m, k) ** 2 for k in range(1, m + 1)]
        assert turan_int_sign(P, -12, m * m) < 0, f"b=1 failed at m={m}"

    # b = 2: W_{(2m-2,m)/(m-2)}(t) / t = (m-1)^2 + sum_{k=2}^m C(m,k)^2 t^{k-1}
    for m in range(2, 16):
        expected = [0, (m - 1) ** 2] + [comb(m, k) ** 2 for k in range(2, m + 1)] + [0] * (m - 1)
        assert W_2row_closed(m - 2, 2, m - 2) == expected
    # Verify ALL 9 <= m <= 249:
    # - 9 <= m <= 45 via exact integer Sturm (plus Turan at small rational for spot check)
    # - 46 <= m <= 249 via exact integer Turan at t = -12/m^2
    for m in range(9, 46):
        Q = [(m - 1) ** 2] + [comb(m, k) ** 2 for k in range(2, m + 1)]
        d, rc, _sqf = sturm_count_real(Q)
        assert d == m - 1 and rc < d, f"b=2 real-rooted at m={m}"
    for m in range(46, 250):
        Q = [(m - 1) ** 2] + [comb(m, k) ** 2 for k in range(2, m + 1)]
        assert turan_int_sign(Q, -12, m * m) < 0, f"b=2 Turan failed at m={m}"

    # Analytic uniform box bound for ALL m >= 250 (both b=1 and b=2)
    check_analytic_box_bounds(u=8, K=35, M0=250)
    print("[PASS] Step 4: Infinite families certified for ALL m >= 11 (b=1 ribbons) and ALL m >= 9 (b=2).")


def check_step_5_b1_boundary():
    # First asymmetric b=1 failure for fixed p = 7 at (p, q) = (7, 20) -> (26, 7)/(6), n = 27.
    # Minimum-size asymmetric b=1 failures occur at (9, 12) and (10, 11) (n = 21).
    for p, q in [(7, 20), (8, 15), (9, 12), (10, 11)]:
        poly = [comb(p, k) * comb(q, k) for k in range(1, p + 1)]
        assert W_2row_closed(p - 1, 1, q - 1)[1:p + 1] == poly
        d, rc, sqf = sturm_count_real(poly)
        assert d == p - 1 and rc == p - 3 and sqf
    # Verify p = 1..6 for q = p..25 all real-rooted
    for p in range(1, 7):
        for q in range(p, 26):
            poly = [comb(p, k) * comb(q, k) for k in range(1, p + 1)]
            d, rc, sqf = sturm_count_real(poly)
            assert d == p - 1 and rc == p - 1 and sqf
    # Verify (20,11)/(10) Turan violation at -1/8
    p_201110 = [comb(10, k) * comb(11, k) for k in range(1, 11)]
    assert turan_int_sign(p_201110, -1, 8) < 0
    print("[PASS] Step 5: b=1 (H_{p,q}-1)/t boundary verified: (7,20), (8,15), (9,12), (10,11) fail; p<=6 pass for q<=25.")


if __name__ == "__main__":
    check_step_1_formulas()
    check_step_2_minimal_counterexample()
    check_step_3_n18_n19_counterexamples()
    check_step_4_infinite_families()
    check_step_5_b1_boundary()
    print("ALL OPEN-012 VERIFICATION CHECKS PASSED.")
