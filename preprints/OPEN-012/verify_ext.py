#!/usr/bin/env python3
"""Exact integer/rational verification of OPEN-012 extensions (zero floats).

Verifies:
1. Complete 2-row ribbon dichotomy for W_{(p+q-1,p)/(p-1)}(t) = t * P_{p,q}(t):
   (a) p in {1,2,3,4,5}: real-rooted for ALL integers q >= p via exact
       discriminant and Ferrari quartic-invariant shifted-polynomial proofs.
   (b) Laguerre limit Q_p(x) = sum_{k=1}^p C(p,k) x^{k-1}/k! is NOT real-rooted
       for EVERY p >= 6 (exact integer Sturm for p <= 15; Turan at x = -12/p for
       6 <= p <= 124; uniform alpha-box bound at u = 8 for all p >= 125).
   (c) Exact minimum failing q_0(p) and complete failure for ALL q >= q_0(p):
       p=6: q_0=36 (shifted Turan at -13/(6q) for ALL q >= 36!),
       p=7: q_0=20 (Sturm 20..22, shifted Turan at -12/(7q) for q >= 23),
       p=8: q_0=15 (Sturm 15..16, shifted Turan at -12/(8q) for q >= 17),
       p=9: q_0=12 (Sturm 12..13, shifted Turan at -12/(9q) for q >= 14),
       p=10: q_0=11 (Sturm 11, shifted Turan at -12/(10q) for q >= 12),
       11 <= p <= 249: exact integer shifted Turan at -12/(pq) for ALL q >= p
       (strict negativity of all coefficients of (B^2 - AC)(p + s), closing the
       entire remaining strip!).
   (d) Uniform alpha-box bound at u=8, K=35, M_0=250 certifying non-real-rootedness
       for ALL p, q >= 250 simultaneously.
   (e) Also verifies squarefreeness of P_{m,2} (b=2) for all 9 <= m <= 45.
2. General 2-row limit R_{a,b}(x) = L_{a+b}(x) - L_{b-1}(x):
   table for a in 0..10, b in 1..8, and exact Laguerre identity for a = 1 (coefficientwise for 1 <= b <= 15).
3. Connected 3-row (and >= 3-column) counterexamples:
   - Exact exhaustive integer 3x3 Jacobi-Trudi + primitive Sturm sweep of all
     connected 3-row skew shapes modulo 180-degree rotation for n <= 21:
     6,460 representatives total (5,097 for n <= 20 with 0 failures; 5,094 if
     also quotiented by conjugation on 3-column shapes; 1,363 at n = 21 with
     exactly 4 failures).
   - Exact 3x3 Jacobi-Trudi + Sturm + Turan + strict ULC for all four n=21 orbits.
   - Exact 2-term formula for (p+q-b, p+q-b, q)/(p+q-b-1, q-b) (p >= b, q >= b)
     verified against 3x3 Jacobi-Trudi, boundary p=b cases (incl. p=b=1), and
     small brute-force SYT enumeration.
   - Infinite 3-row families:
       (p=7, b=3): (q+4, q+4, q)/(q+3, q-3) fails for EVERY integer q >= 17;
       (p=6, b=3): (q+3, q+3, q)/(q+2, q-3) fails for EVERY integer q >= 37.
4. Ultra-log-concavity (ULC) of reduced polynomials W_hat(t) = t^{-nu(W)} W(t):
   - Algebraic identities checked for b=1 ribbons (3 <= p <= 15, p <= q <= 25) and b=2 two-row shapes
     (0 <= a, c <= 15; both W and W/t are strictly ULC since nu(W) = 1).
   - Zero failures of STRICT ULC for W_hat across: all 2-row shapes
     (0 <= a, c <= 15, 1 <= b <= 15), all 5,097 connected 3-row rotation
     representatives with n <= 20 (exact minimum ratio 1701/1360 attained at
     (16,16,14)/(13,13), reduced degree 4, reduced index k = 3), the four
     n=21 counterexamples (both W and W/t), and the (p=6,7, b=3) families
     for q <= 60.
"""

if not __debug__:
    raise SystemExit("Run without -O so all assertions execute.")

from fractions import Fraction
from math import comb, factorial, gcd


# ---------- Univariate integer & rational polynomial helpers ----------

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
        prev = ch = 0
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


def turan_eval_frac(coeffs, x):
    d1 = poly_deriv(coeffs)
    d2 = poly_deriv(d1)
    v0 = v1 = v2 = Fraction(0)
    for c in reversed(coeffs):
        v0 = v0 * x + c
    for c in reversed(d1):
        v1 = v1 * x + c
    for c in reversed(d2):
        v2 = v2 * x + c
    return v1 * v1 - v0 * v2


# ---------- Exact univariate Q[q] polynomial arithmetic ----------

def pq_strip(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def pq_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i, x in enumerate(a):
        res[i] += x
    for i, x in enumerate(b):
        res[i] += x
    return pq_strip(res)


def pq_sub(a, b):
    return pq_add(a, [-x for x in b])


def pq_mul(a, b):
    if not a or not b:
        return []
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return pq_strip(res)


def pq_mul_many(*ps):
    r = [Fraction(1)]
    for p in ps:
        r = pq_mul(r, p)
    return r


def pq_scale(a, c):
    c = Fraction(c)
    return [] if c == 0 else [x * c for x in a]


def pq_const(c):
    c = Fraction(c)
    return [] if c == 0 else [c]


def pq_prod_lin(roots):
    r = [Fraction(1)]
    for a in roots:
        r = pq_mul(r, [Fraction(-a), Fraction(1)])
    return r


def pq_falling(k):
    return pq_prod_lin(range(k))


def pq_binom(k):
    return pq_scale(pq_falling(k), Fraction(1, factorial(k)))


def pq_shift(a, s):
    res = []
    for c in reversed(a):
        res = pq_add(pq_mul(res, [Fraction(s), Fraction(1)]), pq_const(c))
    return res


def pq_eval(a, x):
    x = Fraction(x)
    acc = Fraction(0)
    for c in reversed(a):
        acc = acc * x + c
    return acc


def ribbon_turan_poly_q(p, u):
    """Numerator polynomial f_p(q) = q^{2p-2} * Turan(P_{p,q})(-u/(p*q))."""
    d = p - 1
    q_poly = [Fraction(0), Fraction(1)]
    q_pows = [[Fraction(1)]]
    for _ in range(d + 3):
        q_pows.append(pq_mul(q_pows[-1], q_poly))
    V0 = V1 = V2 = []
    for k in range(1, p + 1):
        j = k - 1
        ck = pq_scale(pq_binom(k), comb(p, k))
        tj = Fraction(-u, p) ** j
        V0 = pq_add(V0, pq_scale(pq_mul(ck, q_pows[d - j]), tj))
        if j >= 1:
            tj1 = Fraction(-u, p) ** (j - 1)
            V1 = pq_add(V1, pq_scale(pq_mul(ck, q_pows[d - j + 1]), j * tj1))
        if j >= 2:
            tj2 = Fraction(-u, p) ** (j - 2)
            V2 = pq_add(V2, pq_scale(pq_mul(ck, q_pows[d - j + 2]), j * (j - 1) * tj2))
    return pq_sub(pq_mul(V1, V1), pq_mul(V0, V2))


# ---------- Exact 3x3 Jacobi-Trudi and brute-force SYT ----------

def s3_1m(lam, mu, m):
    l0, l1, l2 = lam
    m0, m1, m2 = mu[0], mu[1], 0
    M = [[0] * 3 for _ in range(3)]
    for i, li in enumerate((l0, l1, l2)):
        for j, mj in enumerate((m0, m1, m2)):
            k = li - mj - i + j
            M[i][j] = 0 if k < 0 else comb(m - 1 + k, k)
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def W3_jt(lam, mu):
    n = sum(lam) - sum(mu)
    vals = [s3_1m(lam, mu, m + 1) for m in range(n + 1)]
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


def poly_int_lin_mul(a, c):
    """Multiply integer polynomial a(s) by (c + s)."""
    r = [0] * (len(a) + 1)
    for i, x in enumerate(a):
        r[i] += c * x
        r[i + 1] += x
    return r


def poly_int_mul_kron(a, b):
    """Exact signed integer polynomial multiplication via Kronecker substitution."""
    la, lb = len(a), len(b)
    if la == 0 or lb == 0:
        return []
    ma = max(abs(x) for x in a)
    mb = max(abs(x) for x in b)
    if ma == 0 or mb == 0:
        return [0] * (la + lb - 1)
    max_coeff = min(la, lb) * ma * mb
    bits = (2 * max_coeff + 1).bit_length()
    B = 1 << bits
    half = B >> 1
    mask = B - 1

    def pack(p):
        acc = 0
        for x in reversed(p):
            acc = (acc << bits) + x
        return acc

    pa = pack(a)
    pb = pa if a is b else pack(b)
    prod = pa * pb
    out = [0] * (la + lb - 1)
    for i in range(la + lb - 1):
        rem = prod & mask
        if rem >= half:
            rem -= B
            prod += B
        out[i] = rem
        prod >>= bits
    assert prod == 0
    return out


def check_ribbon_strip_11_249():
    """Exact integer shifted Turan check closing ALL 11 <= p <= 249, q >= p.

    With d = p - 1 and C_j(q) = C(p, j+1) * (p!/(j+1)!) * p^{d-j} * (-12)^j *
    (q)_{j+1} * q^{d-j}, set A = sum C_j, B = sum j C_j, C = sum j(j-1) C_j.
    Then B^2 - AC = K^2 x^2 Turan(P_{p,q})(x) at x = -12/(pq), K = p! p^d q^d > 0.
    Dividing out gcd_j(c_j) and the positive factor (p+s)^2 preserves the sign.
    We build A(p+s)/(p+s), B(p+s)/(p+s), C(p+s)/(p+s) directly by Horner's rule
    in pure integers and verify EVERY coefficient of (B^2 - AC)(p+s)/(p+s)^2 is < 0.
    """
    for p in range(11, 250):
        d = p - 1
        p_fact = factorial(p)
        cs = [0] * (d + 1)
        pow_p = p ** d
        pow_m12 = 1
        fact_jp1 = 1
        for j in range(d + 1):
            jp1 = j + 1
            fact_jp1 *= jp1
            cs[j] = comb(p, jp1) * (p_fact // fact_jp1) * pow_p * pow_m12
            pow_p //= p
            pow_m12 *= -12
        g = 0
        for x in cs:
            g = gcd(g, abs(x))
        cs = [x // g for x in cs]

        A_in = [cs[d]]
        B_in = [d * cs[d]]
        C_in = [d * (d - 1) * cs[d]]
        ps = [1]
        for j in range(d - 1, -1, -1):
            ps = poly_int_lin_mul(ps, p)
            fac = p - (j + 1)
            A_in = poly_int_lin_mul(A_in, fac)
            B_in = poly_int_lin_mul(B_in, fac)
            C_in = poly_int_lin_mul(C_in, fac)
            cA = cs[j]
            cB = j * cA
            cC = j * (j - 1) * cA
            for i, v in enumerate(ps):
                A_in[i] += cA * v
                B_in[i] += cB * v
                C_in[i] += cC * v

        # Cross-check against direct rational Turan evaluation at q = p for small p
        if p in (11, 15, 20):
            val_s0 = B_in[0] * B_in[0] - A_in[0] * C_in[0]
            assert val_s0 < 0
            P = [comb(p, k) * comb(p, k) for k in range(1, p + 1)]
            assert turan_int_sign(P, -12, p * p) < 0

        B2 = poly_int_mul_kron(B_in, B_in)
        AC = poly_int_mul_kron(A_in, C_in)
        assert len(B2) == len(AC)
        for b2, ac in zip(B2, AC):
            assert b2 - ac < 0, f"Strip shifted Turan failed at p={p}"
    print("[PASS] Ribbon strip: ALL 11 <= p <= 249, q >= p fail Turan at -12/(pq) (exact integer shifted (B^2-AC)(p+s) < 0).")


def W_1pq_1b_closed(p, q, b):
    """Exact 2-term formula for (p+q-b, p+q-b, q)/(p+q-b-1, q-b) (p >= b, q >= b, b >= 1)."""
    assert p >= b and q >= b and b >= 1
    return [0] + [
        p * comb(p, k - 1) * comb(q + 1, k)
        - (p + q - b + 1) * comb(p + q - b + 1, k - 1) * comb(b, k)
        for k in range(1, p + q + 1)
    ]


def W_1pq_1b_poly_q(p, b):
    cs = []
    for j in range(p + 1):
        k = j + 1
        t1 = pq_scale(pq_prod_lin([i - 1 for i in range(k)]), Fraction(p * comb(p, j), factorial(k)))
        r0 = -(p - b + 1)
        t2_facs = [r0] + [r0 + i for i in range(j)]
        t2 = pq_scale(pq_prod_lin(t2_facs), Fraction(comb(b, k), factorial(j)))
        cs.append(pq_sub(t1, t2))
    return cs


def turan_1pq_1b_poly_q(p, b, num, den):
    """Numerator polynomial q^{2p} * Turan(W/t)(num/(den*q))."""
    d = p
    cs = W_1pq_1b_poly_q(p, b)
    q_poly = [Fraction(0), Fraction(1)]
    q_pows = [[Fraction(1)]]
    for _ in range(d + 3):
        q_pows.append(pq_mul(q_pows[-1], q_poly))
    V0 = V1 = V2 = []
    for j in range(d + 1):
        tj = Fraction(num, den) ** j
        V0 = pq_add(V0, pq_scale(pq_mul(cs[j], q_pows[d - j]), tj))
        if j >= 1:
            tj1 = Fraction(num, den) ** (j - 1)
            V1 = pq_add(V1, pq_scale(pq_mul(cs[j], q_pows[d - j + 1]), j * tj1))
        if j >= 2:
            tj2 = Fraction(num, den) ** (j - 2)
            V2 = pq_add(V2, pq_scale(pq_mul(cs[j], q_pows[d - j + 2]), j * (j - 1) * tj2))
    return pq_sub(pq_mul(V1, V1), pq_mul(V0, V2))


# ---------- Checks ----------

def check_q1a_p_le_5():
    # p = 3 (quadratic): discriminant > 0 for all q >= 3
    a0, a1, a2 = [pq_scale(pq_binom(k), comb(3, k)) for k in range(1, 4)]
    disc3 = pq_sub(pq_mul(a1, a1), pq_scale(pq_mul(a0, a2), 4))
    sh3 = pq_shift(disc3, 3)
    assert sh3 and all(c > 0 for c in sh3)

    # p = 4 (cubic): discriminant > 0 for all q >= 4
    c0, c1, c2, c3 = [pq_scale(pq_binom(k), comb(4, k)) for k in range(1, 5)]
    disc4 = pq_add(
        pq_add(
            pq_sub(pq_mul_many(c2, c2, c1, c1), pq_scale(pq_mul_many(c3, c1, c1, c1), 4)),
            pq_sub(pq_scale(pq_mul_many(c2, c2, c2, c0), -4), pq_scale(pq_mul_many(c3, c3, c0, c0), 27)),
        ),
        pq_scale(pq_mul_many(c3, c2, c1, c0), 18),
    )
    sh4 = pq_shift(disc4, 4)
    assert sh4 and all(c > 0 for c in sh4)

    # p = 5 (quartic): P < 0, D < 0, Delta > 0 for all q >= 5
    # Factor out q/120 from each coeff so a = (q-1)(q-2)(q-3)(q-4) > 0 for q >= 5
    g0 = pq_const(600)
    g1 = pq_scale(pq_prod_lin([1]), 600)
    g2 = pq_scale(pq_prod_lin([1, 2]), 200)
    g3 = pq_scale(pq_prod_lin([1, 2, 3]), 25)
    g4 = pq_prod_lin([1, 2, 3, 4])
    for k, gk in enumerate((g0, g1, g2, g3, g4), start=1):
        assert pq_scale(pq_mul([Fraction(0), Fraction(1)], gk), Fraction(1, 120)) == pq_scale(pq_binom(k), comb(5, k))

    a, b, c, d, e = g4, g3, g2, g1, g0
    P_q = pq_sub(pq_scale(pq_mul(a, c), 8), pq_scale(pq_mul(b, b), 3))
    D_q = pq_add(
        pq_add(
            pq_sub(pq_scale(pq_mul_many(a, a, a, e), 64), pq_scale(pq_mul_many(a, a, b, d), 16)),
            pq_sub(pq_scale(pq_mul_many(a, b, b, c), 16), pq_scale(pq_mul_many(a, a, c, c), 16)),
        ),
        pq_scale(pq_mul_many(b, b, b, b), -3),
    )
    terms = [
        (256, (a, a, a, e, e, e)),
        (-192, (a, a, b, d, e, e)),
        (-128, (a, a, c, c, e, e)),
        (144, (a, a, c, d, d, e)),
        (-27, (a, a, d, d, d, d)),
        (144, (a, b, b, c, e, e)),
        (-6, (a, b, b, d, d, e)),
        (-80, (a, b, c, c, d, e)),
        (18, (a, b, c, d, d, d)),
        (16, (a, c, c, c, c, e)),
        (-4, (a, c, c, c, d, d)),
        (-27, (b, b, b, b, e, e)),
        (18, (b, b, b, c, d, e)),
        (-4, (b, b, b, d, d, d)),
        (-4, (b, b, c, c, c, e)),
        (1, (b, b, c, c, d, d)),
    ]
    Delta_q = []
    for coef, facs in terms:
        Delta_q = pq_add(Delta_q, pq_scale(pq_mul_many(*facs), coef))

    assert all(x < 0 for x in pq_shift(P_q, 5))
    assert all(x < 0 for x in pq_shift(D_q, 5))
    assert all(x > 0 for x in pq_shift(Delta_q, 5))

    # Cross-check exact relation between (P, D, Delta) and depressed quartic at q = 5, 7
    for q in (5, 7):
        av, bv, cv, dv, ev = [pq_eval(x, q) for x in (a, b, c, d, e)]
        pt = pq_eval(P_q, q) / (8 * av * av)
        qt = (bv ** 3 - 4 * av * bv * cv + 8 * av * av * dv) / (8 * av ** 3)
        rt = (16 * av * bv * bv * cv - 64 * av * av * bv * dv + 256 * av ** 3 * ev - 3 * bv ** 4) / (256 * av ** 4)
        # D = 64 a^4 (4 r~ - p~^2) -> check sign!
        # Actually compute exact constant: D / (16 a^4) vs 4 r~ - p~^2
        assert pq_eval(D_q, q) == 16 * av ** 4 * (4 * rt - pt * pt)
        Delta_dep = (
            256 * rt ** 3 - 128 * pt ** 2 * rt ** 2 + 144 * pt * qt ** 2 * rt
            - 27 * qt ** 4 + 16 * pt ** 4 * rt - 4 * pt ** 3 * qt ** 2
        )
        assert pq_eval(Delta_q, q) == av ** 6 * Delta_dep
        assert pt < 0 and (pt * pt - 4 * rt) > 0 and Delta_dep > 0
        # Confirm q = 5 genuinely has q_tilde > 0 (6425/8), exercising the signed s3 choice
        if q == 5:
            assert qt == Fraction(6425, 8) and qt > 0

    # Sanity check Sturm for p = 1..5, p <= q <= 30
    for p in range(1, 6):
        for q in range(p, 31):
            P = [comb(p, k) * comb(q, k) for k in range(1, p + 1)]
            d, rc, sqf = sturm_count_real(P)
            assert (d, rc, sqf) == (p - 1, p - 1, True)
    print("[PASS] Q1a: P_{p,q}(t) real-rooted for ALL q >= p and p in {1,2,3,4,5} (exact shifted invariants).")


def check_alpha_box(u=8, K=35, M0=250):
    """Exact rational box covering ALL p in [1,inf), q in [1,inf] with alpha=(1/p+1/q)/2 <= 1/M0."""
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
    L0 = g_lo[0] - max(Fraction(0), h_hi[0]) / M0 - T_hi[0] / (2 * M0 * M0)
    L2 = g_lo[2] - max(Fraction(0), h_hi[2]) / M0 - T_hi[2] / (2 * M0 * M0)
    U1 = max(abs(g_lo[1]), abs(g_hi[1])) + max(abs(h_lo[1]), abs(h_hi[1])) / M0 + T_hi[1] / (2 * M0 * M0)
    assert L0 > 0 and L2 > 0 and U1 * U1 - L0 * L2 < 0
    return L0, L2, U1


def check_q1b_q1c_q1d_ribbons():
    # Q1b: Q_p(x) = sum_{k=1}^p C(p,k) x^{k-1}/k!
    expected_nonreal = {
        1: 0, 2: 0, 3: 0, 4: 0, 5: 0,
        6: 2, 7: 2, 8: 2, 9: 2, 10: 2, 11: 2, 12: 2, 13: 2, 14: 2, 15: 4,
    }
    for p, nr in expected_nonreal.items():
        Q = [comb(p, k) * factorial(p) // factorial(k) for k in range(1, p + 1)]
        d, rc, sqf = sturm_count_real(Q)
        assert d == p - 1 and d - rc == nr and sqf
    # Exact Turan violation at x = -12/p for ALL 6 <= p <= 124
    for p in range(6, 125):
        Q = [comb(p, k) * factorial(p) // factorial(k) for k in range(1, p + 1)]
        assert turan_int_sign(Q, -12, p) < 0, f"Q_{p} failed at -12/p"
    # Uniform alpha-box certifies Q_p at -8/p for ALL p >= 125 (alpha = 1/(2p) <= 1/250)
    # AND certifies P_{p,q} at -8/(pq) for ALL p, q >= 250 (alpha = (1/p+1/q)/2 <= 1/250)
    L0, L2, U1 = check_alpha_box(u=8, K=35, M0=250)
    assert U1 * U1 - L0 * L2 < 0

    # Also sanity-check the product inequality for alpha = 1/(2p) at finite (p, k)
    for p in (1, 2, 5, 10):
        alpha = Fraction(1, 2 * p)
        for k in range(0, 12):
            prod = Fraction(1)
            for j in range(k + 1):
                prod *= Fraction(p - j, p)
            s = k * (k + 1) * alpha
            assert 1 - s <= prod <= 1 - s + s * s / 2

    # Q1c: Exact minimum failing q_0(p) and ALL q >= q_0(p) for p = 6..10
    cases = [
        (6, 36, 13, 36),   # p=6: ALL q>=36 fail Turan at -13/(6q)!
        (7, 20, 12, 23),   # p=7: Sturm 20..22, shifted Turan at -12/(7q) for q>=23
        (8, 15, 12, 17),   # p=8: Sturm 15..16, shifted Turan at -12/(8q) for q>=17
        (9, 12, 12, 14),   # p=9: Sturm 12..13, shifted Turan at -12/(9q) for q>=14
        (10, 11, 12, 12),  # p=10: Sturm 11, shifted Turan at -12/(10q) for q>=12
    ]
    for p, q0, u, q1 in cases:
        # Real-rooted for all p <= q < q0
        for q in range(p, q0):
            P = [comb(p, k) * comb(q, k) for k in range(1, p + 1)]
            d, rc, sqf = sturm_count_real(P)
            assert (d, rc, sqf) == (p - 1, p - 1, True), f"Expected real at ({p},{q})"
        # Exact Sturm fails for q0 <= q < q1
        for q in range(q0, q1):
            P = [comb(p, k) * comb(q, k) for k in range(1, p + 1)]
            d, rc, sqf = sturm_count_real(P)
            assert d == p - 1 and rc == p - 3 and sqf, f"Expected failure at ({p},{q})"
        # Shifted Turan polynomial strictly negative for ALL q >= q1
        fp = ribbon_turan_poly_q(p, u)
        # Cross-check fp against direct turan_eval_frac at q = q1, q1 + 5
        for qtest in (q1, q1 + 5):
            P = [comb(p, k) * comb(qtest, k) for k in range(1, p + 1)]
            direct = turan_eval_frac(P, Fraction(-u, p * qtest))
            assert pq_eval(fp, qtest) == direct * (qtest ** (2 * p - 2))
            assert direct < 0
        sh = pq_shift(fp, q1)
        assert sh and all(c < 0 for c in sh), f"Shift failed at p={p}, q1={q1}"

    # Cross-check exact rational small-q Turan witnesses matching Open012Ext.lean
    small_q_turan = [
        (7, 20, -1, 11), (7, 21, -1, 11), (7, 22, -1, 11),
        (8, 15, -1, 9), (8, 16, -1, 9),
        (9, 12, -1, 8), (9, 13, -1, 9),
        (10, 11, -1, 8),
    ]
    for p, q, num, den in small_q_turan:
        P = [comb(p, k) * comb(q, k) for k in range(1, p + 1)]
        assert turan_int_sign(P, num, den) < 0, f"Small-q Turan failed at ({p},{q}), {num}/{den}"

    # Verify q_0(11) = 11, q_0(12) = 12 (and squarefreeness of b=2 for 9 <= m <= 45)
    for p in (11, 12):
        P = [comb(p, k) * comb(p, k) for k in range(1, p + 1)]
        d, rc, sqf = sturm_count_real(P)
        assert d == p - 1 and rc == p - 3 and sqf
    for m in range(9, 46):
        Q = [(m - 1) ** 2] + [comb(m, k) ** 2 for k in range(2, m + 1)]
        d, rc, sqf = sturm_count_real(Q)
        assert d == m - 1 and sqf and rc < d, f"b=2 check failed at m={m}"

    # Q1d: General 2-row limit R_{a,b}(x)/(-x) = (L_{a+b}(x) - L_{b-1}(x))/(-x)
    # Verify Laguerre identity for a = 1 (coefficientwise for 1 <= b <= 15):
    #   (L_{b+1}(x) - L_{b-1}(x))/(-x) = L_b^{(1)}(x)/(b+1) + L_{b-1}^{(1)}(x)/b
    for b in range(1, 16):
        for j in range(b + 1):
            lhs = Fraction(comb(b + 1, j + 1) - comb(b - 1, j + 1), factorial(j + 1))
            rhs = Fraction(comb(b + 1, j + 1), (b + 1) * factorial(j)) + Fraction(comb(b, j + 1), b * factorial(j))
            assert lhs == rhs
    # Verify non-real counts of R_{a,b} for b=1..8, a=0..10
    expected_R = [
        [0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2],  # b=1
        [0, 0, 0, 2, 2, 2, 2, 2, 2, 4, 4],  # b=2
        [0, 0, 0, 2, 2, 2, 2, 2, 4, 4, 4],  # b=3
        [0, 0, 2, 2, 2, 0, 4, 4, 4, 4, 4],  # b=4
        [0, 0, 2, 2, 0, 2, 4, 2, 4, 4, 4],  # b=5
        [0, 0, 2, 2, 2, 2, 4, 4, 4, 2, 6],  # b=6
        [0, 0, 2, 2, 2, 4, 4, 2, 4, 6, 6],  # b=7
        [0, 0, 2, 0, 2, 4, 2, 4, 2, 6, 6],  # b=8
    ]
    for bi, row in enumerate(expected_R):
        b = bi + 1
        for a, exp_nr in enumerate(row):
            p = a + b
            c = [(comb(p, k) - comb(b - 1, k)) * factorial(p) // factorial(k) for k in range(1, p + 1)]
            d, rc, sqf = sturm_count_real(c)
            assert d - rc == exp_nr and sqf, f"R_{{{a},{b}}}: got {d-rc}, exp {exp_nr}"
    print("[PASS] Q1b-d: Q_p fails for ALL p>=6; exact q_0(6..10) & ALL q>=q_0; alpha-box for p,q>=250; R_{a,b} table & a=1 identity (b<=15) verified.")


def _shape_3row_from_wo(w, o):
    w1, w2, w3 = w
    o1, o2 = o
    L = [0, 0, 0]
    R = [w1, 0, 0]
    R[1] = L[0] + o1
    L[1] = R[1] - w2
    R[2] = L[1] + o2
    L[2] = R[2] - w3
    s = L[2]
    lam = (R[0] - s, R[1] - s, R[2] - s)
    mu = (L[0] - s, L[1] - s)
    return lam, mu


def _rot180_any(lam, mu):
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


def _conj_any(lam, mu):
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


def _norm_mu(mu):
    mu = tuple(mu)
    while mu and mu[-1] == 0:
        mu = mu[:-1]
    return mu


def check_exact_3row_sweep():
    """Exact integer 3x3 Jacobi-Trudi + primitive Sturm sweep of ALL connected
    3-row skew shapes modulo 180-degree rotation for n <= 21, plus exact strict
    ULC check for reduced polynomials W_hat(t) = t^{-nu(W)} W(t) for n <= 20."""
    expected_rot_counts = {18: 738, 19: 915, 20: 1122, 21: 1363}
    expected_fails_21 = {
        ((17, 17, 11), (16, 8), 9, 7),
        ((16, 16, 11), (15, 7), 9, 7),
        ((17, 17, 10), (16, 7), 10, 8),
        ((16, 16, 10), (15, 6), 10, 8),
    }
    total_rot_le20 = 0
    total_full_le20 = 0
    total_rot_21 = 0
    found_fails_21 = set()
    min_ulc = None
    min_info = None

    for n in range(3, 22):
        cnt_rot = 0
        seen_full = set()
        for w1 in range(1, n - 1):
            for w2 in range(1, n - w1):
                w3 = n - w1 - w2
                for o1 in range(1, min(w1, w2) + 1):
                    for o2 in range(1, min(w2, w3) + 1):
                        if (w1, w2, w3, o1, o2) > (w3, w2, w1, o2, o1):
                            continue
                        cnt_rot += 1
                        lam, mu = _shape_3row_from_wo((w1, w2, w3), (o1, o2))
                        mu_n = _norm_mu(mu)
                        cl, cm = _conj_any(lam, mu_n)
                        orb = {
                            (lam, mu_n),
                            _rot180_any(lam, mu_n),
                            (cl, cm),
                            _rot180_any(cl, cm),
                        }
                        seen_full.add(min(orb))

                        W = poly_strip(W3_jt(lam, mu))
                        d, rc, sqf = sturm_count_real(W)
                        assert sqf, f"Non-squarefree W_hat at {lam}/{mu}"
                        if n <= 20:
                            assert rc == d, f"Unexpected 3-row failure at n={n}: {lam}/{mu}"
                            tz = next(i for i, x in enumerate(W) if x != 0)
                            P = W[tz:]
                            pd = len(P) - 1
                            for k in range(1, pd):
                                num = P[k] * P[k] * k * (pd - k)
                                den = P[k - 1] * P[k + 1] * (k + 1) * (pd - k + 1)
                                assert num > den, f"Strict ULC fail on W_hat at {lam}/{mu}, k={k}"
                                rat = Fraction(num, den)
                                if min_ulc is None or rat < min_ulc:
                                    min_ulc = rat
                                    min_info = (n, lam, mu, k, tz, pd)
                        elif rc < d:
                            found_fails_21.add((lam, mu, d, rc))
        if n in expected_rot_counts:
            assert cnt_rot == expected_rot_counts[n], f"n={n}: got {cnt_rot}"
        if n <= 20:
            total_rot_le20 += cnt_rot
            total_full_le20 += len(seen_full)
        else:
            total_rot_21 = cnt_rot

    assert total_rot_le20 == 5097
    assert total_full_le20 == 5094
    assert total_rot_21 == 1363
    assert found_fails_21 == expected_fails_21
    assert min_ulc == Fraction(1701, 1360)
    assert min_info == (20, (16, 16, 14), (13, 13), 3, 2, 4)
    # Explicitly confirm W_{(2,2,2)}(t) = t^2 + 3t^3 + t^4 has repeated root 0 (nu=2)
    assert poly_strip(W3_jt((2, 2, 2), (0, 0))) == [0, 0, 1, 3, 1]
    print("[PASS] Exact 3-row sweep n<=21: 5,097 rot reps (5,094 mod conj) for n<=20 with 0 fails; 1,363 at n=21 with exact 4 fails; min W_hat ULC = 1701/1360 at (16,16,14)/(13,13), k=3.")


def check_q2_3row_counterexamples():
    # 1. Verify exact 2-term formula against brute force (small n) and 3x3 JT (larger),
    #    including boundary cases p = b (including p = b = 1).
    for p in range(1, 5):
        for q in range(1, 5):
            for b in range(1, min(p, q) + 1):
                if p + q + 1 > 7:
                    continue
                lam = (p + q - b, p + q - b, q)
                mu = (p + q - b - 1, q - b)
                assert W_1pq_1b_closed(p, q, b) == W_skew_brute(lam, mu)
    for p in range(1, 12):
        for q in range(1, 13):
            for b in range(1, min(p, q) + 1):
                lam = (p + q - b, p + q - b, q)
                mu = (p + q - b - 1, q - b)
                assert W_1pq_1b_closed(p, q, b) == W3_jt(lam, mu)
    # Explicit boundary checks at p = b (incl. p = b = 1)
    assert W_1pq_1b_closed(1, 1, 1) == W3_jt((1, 1, 1), (0, 0))
    for p in (2, 3, 5, 8):
        assert W_1pq_1b_closed(p, p, p) == W3_jt((p, p, p), (p - 1, 0))
        assert W_1pq_1b_closed(p, p + 3, p) == W3_jt((p + 3, p + 3, p + 3), (p + 2, 3))

    # 2. Verify all four n=21 connected 3-row counterexamples (each has >= 3 rows and >= 16 cols)
    ce21 = [
        ((17, 17, 11), (16, 8), 9, 7, Fraction(-2, 3)),
        ((16, 16, 11), (15, 7), 9, 7, Fraction(-5, 4)),
        ((17, 17, 10), (16, 7), 10, 8, Fraction(-2, 3)),
        ((16, 16, 10), (15, 6), 10, 8, Fraction(-6, 5)),
    ]
    for lam, mu, exp_d, exp_rc, tx in ce21:
        assert len(lam) == 3 and lam[0] >= 3 and sum(lam) - sum(mu) == 21
        W = poly_strip(W3_jt(lam, mu))
        assert W[0] == 0 and W[1] != 0
        P = W[1:]
        d, rc, sqf = sturm_count_real(P)
        assert (d, rc, sqf) == (exp_d, exp_rc, True)
        assert turan_eval_frac(P, tx) < 0
        # Verify strict ULC of P (degree d) and W (degree d+1)
        for j in range(1, d):
            assert P[j] ** 2 * j * (d - j) > P[j - 1] * P[j + 1] * (j + 1) * (d - j + 1)
        for k in range(1, d + 1):
            assert W[k] ** 2 * k * (d + 1 - k) > W[k - 1] * W[k + 1] * (k + 1) * (d + 2 - k)

    # 3. Verify two complete infinite 3-row families:
    #    (p=7, b=3): (q+4, q+4, q)/(q+3, q-3) fails for EVERY q >= 17
    #    (p=6, b=3): (q+3, q+3, q)/(q+2, q-3) fails for EVERY q >= 37
    inf3 = [
        (7, 3, 17, -15, 2, 42),
        (6, 3, 37, -19, 2, 47),
    ]
    for p, b, q0, num, den, q1 in inf3:
        # Check real-rooted right before q0
        W_prev = poly_strip(W_1pq_1b_closed(p, q0 - 1, b))[1:]
        d, rc, sqf = sturm_count_real(W_prev)
        assert d == p and rc == p and sqf
        # Exact Sturm for q0 <= q < q1
        for q in range(q0, q1):
            lam = (p + q - b, p + q - b, q)
            mu = (p + q - b - 1, q - b)
            W_cl = poly_strip(W_1pq_1b_closed(p, q, b))
            if q == q0:
                assert W_cl == poly_strip(W3_jt(lam, mu))
            P = W_cl[1:]
            d, rc, sqf = sturm_count_real(P)
            assert d == p and rc == p - 2 and sqf, f"Failed Sturm at (p={p},b={b},q={q})"
        # Shifted Turan polynomial strictly negative for ALL q >= q1
        fp = turan_1pq_1b_poly_q(p, b, num, den)
        # Cross-check fp against direct turan_eval_frac at q = q1, q1 + 5
        for qtest in (q1, q1 + 5):
            P = poly_strip(W_1pq_1b_closed(p, qtest, b))[1:]
            direct = turan_eval_frac(P, Fraction(num, den * qtest))
            assert pq_eval(fp, qtest) == direct * (qtest ** (2 * p))
            assert direct < 0
        sh = pq_shift(fp, q1)
        assert sh and all(c < 0 for c in sh), f"Shift failed for (p={p},b={b},q1={q1})"
    print("[PASS] Q2: Four n=21 3-row counterexamples + exact 2-term formula + infinite families (p=7,b=3,q>=17) & (p=6,b=3,q>=37).")


def check_q3_ulc():
    # 1. Exact algebraic ULC identities for b=1 ribbons (3 <= p <= 15, p <= q <= 25)
    for p in range(3, 16):
        for q in range(p, 26):
            P = [comb(p, k) * comb(q, k) for k in range(1, p + 1)]
            d = p - 1
            for j in range(1, d):
                ratio = Fraction(P[j] ** 2 * j * (d - j), P[j - 1] * P[j + 1] * (j + 1) * (d - j + 1))
                assert ratio == Fraction(j * (j + 2) ** 2 * (q - j), (j + 1) ** 3 * (q - j - 1)) > 1
            W = [0] + P
            for k in range(1, p):
                lhs = W[k] ** 2 * k * (p - k)
                rhs = W[k - 1] * W[k + 1] * (k + 1) * (p - k + 1)
                assert lhs > rhs
                if k >= 2:
                    assert Fraction(lhs, rhs) == Fraction((k + 1) * (q - k + 1), k * (q - k)) > 1

    # 2. b=2 two-row shapes: W[1] = (p-1)(q-1) < pq strictly increases the ratio at j=1 / k=2
    for a in range(0, 16):
        for c in range(0, 16):
            p, q = a + 2, c + 2
            W = [comb(q, k) * comb(p, k) - comb(1, k) * comb(a + c + 3, k) for k in range(min(p, q) + 1)]
            assert W[0] == 0 and W[1] == (p - 1) * (q - 1) < p * q
            P = W[1:]
            d = len(P) - 1
            for j in range(1, d):
                assert P[j] ** 2 * j * (d - j) > P[j - 1] * P[j + 1] * (j + 1) * (d - j + 1)
            for k in range(1, d + 1):
                assert W[k] ** 2 * k * (d + 1 - k) > W[k - 1] * W[k + 1] * (k + 1) * (d + 2 - k)

    # 3. Exhaustive check of strict ULC of W_hat for general 2-row shapes (0 <= a, c <= 15, 1 <= b <= 15)
    for a in range(16):
        for b in range(1, 16):
            for c in range(16):
                W = [comb(b + c, k) * comb(a + b, k) - comb(b - 1, k) * comb(a + b + c + 1, k)
                     for k in range(min(a + b, b + c) + 1)]
                W = poly_strip(W)
                tz = next(i for i, x in enumerate(W) if x != 0)
                P = W[tz:]
                d = len(P) - 1
                for j in range(1, d):
                    assert P[j] ** 2 * j * (d - j) > P[j - 1] * P[j + 1] * (j + 1) * (d - j + 1)

    # 4. Infinite 3-row families (p=6,7, b=3) for q = 3..60
    for p, b in ((6, 3), (7, 3)):
        for q in range(b, 61):
            P = poly_strip(W_1pq_1b_closed(p, q, b))[1:]
            d = len(P) - 1
            for j in range(1, d):
                assert P[j] ** 2 * j * (d - j) > P[j - 1] * P[j + 1] * (j + 1) * (d - j + 1)
    print("[PASS] Q3: Strict ULC verified for b=1 (3<=p<=15, q<=25), b=2 (a,c<=15), 2-row W_hat (a,c<=15, b<=15), and 3-row families (q<=60).")


if __name__ == "__main__":
    check_q1a_p_le_5()
    check_q1b_q1c_q1d_ribbons()
    check_ribbon_strip_11_249()
    check_exact_3row_sweep()
    check_q2_3row_counterexamples()
    check_q3_ulc()
    print("ALL OPEN-012 EXTENSION VERIFICATION CHECKS PASSED.")
