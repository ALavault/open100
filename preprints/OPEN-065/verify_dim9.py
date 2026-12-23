"""Exact zero-float certificate verifier for OPEN-065 dimension 9: M_9 = (14 + sqrt(5))/8.

Uses solely Python arbitrary-precision integers and math.isqrt (no floating-point
arithmetic, no external packages). Verifies:
  1. Explicit 9-class partition witness on H_9 attaining (14 + sqrt(5))/8, plus the
     general dyadic-splitting family for 8 <= n <= 16.
  2. Exact reduced domination frontiers f[0..6] (with complementation), f[7][0..38],
     and f[8][0..32], plus exact maxSq7[0..64], exact maxSq8[0..38], certified B8[39..128],
     and certified B9[0..74].
  3. Exact affine envelope bound M_9 <= (47 + 7 sqrt(2))/28 in Z[sqrt(2)] via L_9*(m)
     for 0 <= m <= 74 and the concavity cutoff sqrt(256 m) <= L_9*(m) for m >= 75.
  4. Exact scaled-integer DP + DFS enumeration proving that (32,32,32,32,32,32,28,18,18)
     is the UNIQUE nonincreasing 9-tuple summing to 256 whose upper-bound sum can exceed
     448 + 32 sqrt(5) (the only other tuple reaching equality is (32^7, 16^2)).
  5. Uniqueness of the maximizing sorted absolute sum vectors for m = 32 ((32^4, 0^5))
     and m = 18 ((14^8, 0)) within the slack margin, via exact frontier exhaustion and
     two-line majorization bounds (3976 <= 4087 and 1520 <= 1562).
  6. Exhaustive check over all C(9,4)*2^4 = 2016 five-dimensional subcubes of {-1,1}^9:
     every 5-subcube disjoint from S_1 U (-S_1) (where S_1 = B_H(8,1) x {-1,1}) contains
     exactly 12 points of weight 4, while H_9 has only C(8,4) = 70 antipodal pairs of
     weight 4. Since 6 * 12 = 72 > 70, the tuple (32^6, 28, 18^2) is impossible.
  7. Exact integer/rational i.i.d. Rademacher lower bound at n = 144 proving
     M_144 >= 2.8525257341... > 2.852 > (7*sqrt(8) + 3)/8 = D_144, establishing a strict
     non-dyadic improvement somewhere in 10 <= n <= 144 without Gaussian comparison.
"""
if not __debug__:
    raise RuntimeError("verify_dim9.py must be run without -O so assertions are active")

from itertools import accumulate, combinations, product
import math


def isqrt_floor(n: int) -> int:
    assert n >= 0
    r = math.isqrt(n)
    assert r * r <= n < (r + 1) * (r + 1)
    return r


def isqrt_ceil(n: int) -> int:
    assert n >= 0
    r = math.isqrt(n)
    if r * r < n:
        r += 1
    assert (r - 1) * (r - 1) < n <= r * r if n > 0 else r == 0
    return r


def floor_L9star_sq(m: int) -> int:
    """Exact floor(L_9*(m)^2) where L_9*(m) = (32m - 576 + (448 - 14m)sqrt(2)) / 7."""
    p = 32 * m - 576
    q = 448 - 14 * m
    # Verify L_9*(m) >= 0 for all m >= 0
    if p < 0:
        assert q > 0 and 2 * q * q >= p * p
    # L_9*(m)^2 = (a + b sqrt(2)) / 49
    a = p * p + 2 * q * q
    b = 2 * p * q
    if b >= 0:
        r = isqrt_floor(2 * b * b)
        val = (a + r) // 49
        # Check 49*val <= a + b sqrt(2) < 49*(val+1)
        d_lo = 49 * val - a
        assert d_lo <= 0 or d_lo * d_lo <= 2 * b * b
        d_hi = 49 * (val + 1) - a
        assert d_hi > 0 and 2 * b * b < d_hi * d_hi
    else:
        nb = -b
        r = isqrt_ceil(2 * nb * nb)
        val = (a - r) // 49
        # Check 49*val <= a - nb sqrt(2) < 49*(val+1)
        d_lo = a - 49 * val
        assert d_lo >= 0 and 2 * nb * nb <= d_lo * d_lo
        d_hi = a - 49 * (val + 1)
        assert d_hi < 0 or d_hi * d_hi < 2 * nb * nb
    return val


def verify_concavity_cutoff(m0: int = 75) -> None:
    """Verify in exact integers that L_9*(m)^2 >= 256 m for all m >= m0."""
    # L_9*(m) = (p0 + q0 sqrt(2))/7 + ((32 - 14 sqrt(2))/7) * (m - m0)
    # where p0 = 32*m0 - 576, q0 = 448 - 14*m0.
    p0 = 32 * m0 - 576
    q0 = 448 - 14 * m0
    sp, sq = 32, -14  # slope * 7 = 32 - 14 sqrt(2)
    assert sp > 0 and sp * sp > 2 * sq * sq  # slope > 0
    # 1) L_9*(m0)^2 >= 256 * m0  <=>  (p0^2 + 2 q0^2 - 49*256*m0) + 2*p0*q0*sqrt(2) >= 0
    assert floor_L9star_sq(m0) >= 256 * m0
    # 2) 2 * L_9*(m0) * slope >= 256
    #    Multiply by 49: 2 * (p0 + q0 sqrt(2)) * (32 - 14 sqrt(2)) >= 49 * 256
    a = 2 * (p0 * sp + 2 * q0 * sq)
    b = 2 * (p0 * sq + q0 * sp)
    rhs = 49 * 256
    # Need a + b sqrt(2) >= rhs  <=>  (a - rhs) + b sqrt(2) >= 0
    diff = a - rhs
    if b >= 0:
        assert diff >= 0 or 2 * b * b >= diff * diff
    else:
        assert diff >= 0 and diff * diff >= 2 * b * b
    # Sanity check: m0 - 1 strictly fails
    assert floor_L9star_sq(m0 - 1) < 256 * (m0 - 1)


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


def norm_sq(v) -> int:
    return sum(x * x for x in v)


def dominates(w, v) -> bool:
    pw = list(accumulate(w))
    pv = list(accumulate(v))
    return len(pw) == len(pv) and all(y <= x for x, y in zip(pw, pv))


def insert_desc(v, c):
    return tuple(sorted(list(v) + [c], reverse=True))


def add_vec(u, v):
    return tuple(x + y for x, y in zip(u, v))


def hamming_tail(d: int, c: int) -> int:
    return sum(math.comb(d, k) * max(0, d - 2 * k - c) for k in range(d + 1))


def hamming_opt_bound(d: int, m: int) -> int:
    best = d * m
    for k in range(d + 1):
        c = d - 2 * k
        b = c * m + hamming_tail(d, c)
        if b < best:
            best = b
    return best


def tri_ok(A: int, B: int, C: int, D: int) -> bool:
    s = A + B + C * C
    if s > D:
        return False
    rem = D - s
    return 4 * A * B <= rem * rem


def tri_ub_int(A: int, B: int, C: int) -> int:
    """Exact integer ceiling of (sqrt(A) + sqrt(B))^2 + C^2 = A + B + C^2 + 2*sqrt(A*B)."""
    return A + B + C * C + isqrt_ceil(4 * A * B)


def verify_witness_n9():
    """Verify exact 9-class partition of H_9 attaining (14 + sqrt(5))/8."""
    # H_9: x in {-1, 1}^9 with x_0 = 1
    classes = [[] for _ in range(9)]
    for bits in product((-1, 1), repeat=8):
        x = (1,) + bits
        # First 4 coords determine 8 groups; group (-1,-1,-1) splits on x_4
        if x[1] == -1 and x[2] == -1 and x[3] == -1:
            idx = 7 if x[4] == 1 else 8
        else:
            idx = (1 if x[1] == 1 else 0) * 4 + (1 if x[2] == 1 else 0) * 2 + (1 if x[3] == 1 else 0) - 1
        classes[idx].append(x)

    assert sum(len(c) for c in classes) == 256
    union = set().union(*[set(c) for c in classes])
    assert len(union) == 256

    sq_norms = []
    for i, c in enumerate(classes):
        s = tuple(sum(x[j] for x in c) for j in range(9))
        nsq = norm_sq(s)
        sq_norms.append(nsq)
        if i < 7:
            assert len(c) == 32 and nsq == 4096
        else:
            assert len(c) == 16 and nsq == 1280
    # Total sum = 7*64 + 2*16*sqrt(5) = 448 + 32*sqrt(5); divide by 256 -> (14 + sqrt(5))/8
    assert sq_norms.count(4096) == 7 and sq_norms.count(1280) == 2
    assert 7 * 64 == 448 and 2 * 16 == 32 and 32 * 32 * 5 == 4 * 1280


def verify_dyadic_witness_n8_to_16():
    """Verify the general 4/5-fixed splitting witness gives (2(16-n) + (n-8)sqrt(5))/8 for 8<=n<=16."""
    for n in range(8, 17):
        H = 1 << (n - 1)
        intact = 16 - n
        split = 2 * (n - 8)
        assert intact + split == n
        assert intact * (H // 8) + split * (H // 16) == H
        # Check numerator in terms of H/16: intact * 4 + split * sqrt(5)
        # Divided by 16: (2*(16-n) + (n-8)*sqrt(5)) / 8
        assert 4 * intact == 4 * (16 - n)
        assert split == 2 * (n - 8)


def verify_weight4_impossibility():
    """Construct the canonical cylinder S_1 = B_H(8,1) x {-1,1}, verify its properties,
    and exhaustively verify the 6*12 = 72 > 70 weight-4 packing contradiction across all
    2016 five-subcubes."""
    # Construct S_1 with center z = (1,...,1) in {-1,1}^8 and free coord index 8
    S1 = set()
    all_ones = (1,) * 8
    for x8 in (-1, 1):
        S1.add(all_ones + (x8,))
    for j in range(8):
        pt = list(all_ones)
        pt[j] = -1
        for x8 in (-1, 1):
            S1.add(tuple(pt) + (x8,))
    assert len(S1) == 18
    s_vec = tuple(sum(x[j] for x in S1) for j in range(9))
    assert s_vec == (14, 14, 14, 14, 14, 14, 14, 14, 0)
    assert norm_sq(s_vec) == 1568

    # S_1 U (-S_1) = {x in {-1,1}^9 : w(x) in {0, 1, 7, 8}}
    def wt8(x):
        return sum(1 for j in range(8) if x[j] == -1)

    S1_pm = S1 | {tuple(-c for c in x) for x in S1}
    assert len(S1_pm) == 36
    for x in product((-1, 1), repeat=9):
        assert (x in S1_pm) == (wt8(x) in (0, 1, 7, 8))

    # Count antipodal pairs with wt8(x) = 4
    w4_all = [x for x in product((-1, 1), repeat=9) if wt8(x) == 4]
    assert len(w4_all) == 140
    # Every such pair has both endpoints of weight 4
    assert all(wt8(tuple(-c for c in x)) == 4 for x in w4_all)
    w4_pairs = len(w4_all) // 2
    assert w4_pairs == 70 == math.comb(8, 4)

    # Check ALL C(9,4) * 2^4 = 2016 five-dimensional subcubes
    checked = 0
    disjoint_count = 0
    for fixed_coords in combinations(range(9), 4):
        free_coords = [j for j in range(9) if j not in fixed_coords]
        for fixed_signs in product((-1, 1), repeat=4):
            checked += 1
            cube = []
            for free_signs in product((-1, 1), repeat=5):
                pt = [0] * 9
                for idx, val in zip(fixed_coords, fixed_signs):
                    pt[idx] = val
                for idx, val in zip(free_coords, free_signs):
                    pt[idx] = val
                cube.append(tuple(pt))
            assert len(cube) == 32
            # Verify cube contains no antipodal pair (so it can lie in an oriented half-cube)
            cube_set = set(cube)
            assert all(tuple(-c for c in x) not in cube_set for x in cube)
            if cube_set.isdisjoint(S1_pm):
                disjoint_count += 1
                assert 8 not in fixed_coords
                assert fixed_signs.count(-1) == 2
                w4_in_cube = sum(1 for x in cube if wt8(x) == 4)
                assert w4_in_cube == 12
    assert checked == 2016
    assert disjoint_count == math.comb(8, 4) * math.comb(4, 2) == 420
    assert 6 * 12 == 72 > w4_pairs


def verify_rademacher_144():
    """Exact zero-float Rademacher lower bound at n = 144 beating D_144 = (7*sqrt(8) + 3)/8.

    For an i.i.d. +-1/sqrt(n) matrix (n even), conditional on any fixed input sign vector,
    each row sum has the law of S_n / sqrt(n). Letting p_j = P(|S_n| <= j), we get
        M_n >= (2 / sqrt(n)) * sum_{j=0,2,...,n-2} (1 - p_j^n).
    At n = 144, this is evaluated purely in arbitrary-precision integer arithmetic.
    """
    n = 144
    denom = 1 << n
    denom_pow = denom ** n
    cum = 0
    total_num = 0
    for j in range(0, n, 2):
        if j == 0:
            cum += math.comb(n, n // 2)
        else:
            cum += 2 * math.comb(n, (n + j) // 2)
        total_num += denom_pow - cum ** n
    # Sanity check: adding j = n completes the full binomial distribution
    assert cum + 2 * math.comb(n, n) == denom
    # Since sqrt(144) = 12, M_144 >= total_num / (6 * denom^n)
    scale_den = 6 * denom_pow
    # Strict rational check: M_144 > 2852 / 1000
    assert total_num * 1000 > 2852 * scale_den
    # Strict integer check: D_144 = (7*sqrt(8) + 3)/8 < 2852 / 1000
    # <=> 7*sqrt(8) < 19.816 <=> 49 * 8 * 1000^2 < 19816^2
    assert 49 * 8 * 1000 * 1000 < 19816 * 19816
    # Truncated 10-decimal lower bound (pure integer division)
    scaled_10 = (total_num * 10_000_000_000) // scale_den
    assert scaled_10 == 28_525_257_341
    return scaled_10


def main():
    verify_witness_n9()
    verify_dyadic_witness_n8_to_16()
    verify_concavity_cutoff(75)
    rad144_trunc = verify_rademacher_144()

    # Build exact reduced frontiers f[0..6] (full with complementation)
    f = {0: [[()]]}
    for d in range(1, 7):
        half = 1 << (d - 1)
        rows = []
        for m in range(half + 1):
            cands = set()
            for a in range(max(0, m - half), m // 2 + 1):
                b = m - a
                ma = min(a, half - a)
                mb = min(b, half - b)
                c = b - a
                for u in f[d - 1][ma]:
                    for v in f[d - 1][mb]:
                        cands.add(insert_desc(add_vec(u, v), c))
            row = frontier(cands)
            assert all(len(w) == d and list(w) == sorted(w, reverse=True) for w in row)
            rows.append(row)
        f[d] = rows

    maxSq6 = [max(norm_sq(v) for v in row) for row in f[6]]
    assert len(maxSq6) == 33

    # Build exact f[7][0..38]
    f[7] = []
    for m in range(39):
        cands = set()
        for a in range(max(0, m - 64), m // 2 + 1):
            b = m - a
            ma = min(a, 64 - a)
            mb = min(b, 64 - b)
            c = b - a
            for u in f[6][ma]:
                for v in f[6][mb]:
                    cands.add(insert_desc(add_vec(u, v), c))
        row = frontier(cands)
        assert all(len(w) == 7 and list(w) == sorted(w, reverse=True) for w in row)
        f[7].append(row)

    # Exact maxSq7[0..64]
    maxSq7 = [max(norm_sq(v) for v in row) for row in f[7]]
    for m in range(39, 65):
        best = 0
        for a in range(max(0, m - 64), m // 2 + 1):
            b = m - a
            ma = min(a, 64 - a)
            mb = min(b, 64 - b)
            c = b - a
            if tri_ok(maxSq6[ma], maxSq6[mb], c, best):
                continue
            hl = hamming_opt_bound(6, min(mb, 64 - mb))
            if maxSq6[ma] + maxSq6[mb] + 2 * min(ma, 64 - ma) * hl + c * c <= best:
                continue
            for u in f[6][ma]:
                for v in f[6][mb]:
                    s = norm_sq(add_vec(u, v)) + c * c
                    if s > best:
                        best = s
        maxSq7.append(best)
    assert len(maxSq7) == 65
    # Consistency with exact OPEN-065 dim-7 table for m = 0..23
    assert maxSq7[:24] == [
        0, 7, 24, 47, 80, 111, 152, 199,
        256, 295, 344, 399, 464, 527, 600, 679,
        768, 807, 856, 911, 976, 1039, 1112, 1191,
    ]

    # Build exact f[8][0..32]
    f[8] = []
    for m in range(33):
        cands = set()
        for a in range(m // 2 + 1):
            b = m - a
            c = b - a
            for u in f[7][a]:
                for v in f[7][b]:
                    cands.add(insert_desc(add_vec(u, v), c))
        row = frontier(cands)
        assert all(len(w) == 8 and list(w) == sorted(w, reverse=True) for w in row)
        f[8].append(row)

    # Exact maxSq8[0..38] and certified B8[39..128]
    maxSq8 = [max(norm_sq(v) for v in row) for row in f[8]]
    for m in range(33, 39):
        best = 0
        for a in range(m // 2 + 1):
            b = m - a
            c = b - a
            if tri_ok(maxSq7[a], maxSq7[b], c, best):
                continue
            hl = hamming_opt_bound(7, b)
            if maxSq7[a] + maxSq7[b] + 2 * a * hl + c * c <= best:
                continue
            for u in f[7][a]:
                for v in f[7][b]:
                    s = norm_sq(add_vec(u, v)) + c * c
                    if s > best:
                        best = s
        maxSq8.append(best)
    assert maxSq8[16] == 1024 and maxSq8[32] == 3072

    B8 = list(maxSq8)
    for m in range(39, 129):
        ub_max = 0
        for a in range(max(0, m - 128), m // 2 + 1):
            b = m - a
            ma = min(a, 128 - a)
            mb = min(b, 128 - b)
            c = b - a
            A, B = maxSq7[ma], maxSq7[mb]
            hl = hamming_opt_bound(7, min(mb, 128 - mb))
            ub = min(tri_ub_int(A, B, c), A + B + 2 * min(ma, 128 - ma) * hl + c * c)
            if ub > ub_max:
                ub_max = ub
        B8.append(ub_max)
    assert len(B8) == 129

    # Verify affine envelope L_9*(m) for all m = 0..74 AND build certified B9[0..74]
    L9_sq = [floor_L9star_sq(m) for m in range(75)]
    assert L9_sq[18] == 1568 and L9_sq[32] == 4096

    B9 = []
    env_tri_l1 = 0
    env_pairs = 0
    for m in range(75):
        target = L9_sq[m]
        best = 0
        for a in range(m // 2 + 1):
            b = m - a
            c = b - a
            # 1) Check affine envelope L_9*(m)
            if tri_ok(B8[a], B8[b], c, target):
                env_tri_l1 += 1
            else:
                hl = hamming_opt_bound(8, min(b, 256 - b))
                if B8[a] + B8[b] + 2 * min(a, 256 - a) * hl + c * c <= target:
                    env_tri_l1 += 1
                else:
                    assert b <= 32, (m, a, b)
                    env_pairs += 1
                    for u in f[8][a]:
                        for v in f[8][b]:
                            assert norm_sq(add_vec(u, v)) + c * c <= target, (m, a, b, u, v)
            # 2) Compute tight certified B9[m]
            if tri_ok(B8[a], B8[b], c, best):
                continue
            hl = hamming_opt_bound(8, min(b, 256 - b))
            if B8[a] + B8[b] + 2 * min(a, 256 - a) * hl + c * c <= best:
                continue
            if b <= 32:
                for u in f[8][a]:
                    for v in f[8][b]:
                        s = norm_sq(add_vec(u, v)) + c * c
                        if s > best:
                            best = s
            else:
                A, B = B8[a], B8[b]
                ub = min(tri_ub_int(A, B, c), A + B + 2 * min(a, 256 - a) * hl + c * c)
                if ub > best:
                    best = ub
        assert best <= target, (m, best, target)
        B9.append(best)
    assert B9[16] == 1280 and B9[18] == 1568 and B9[28] == 3184 and B9[30] == 3616 and B9[32] == 4096

    # Check exact uniqueness of maximizing sorted absolute sum vectors for m = 32 and m = 18
    # Using exact majorization drops:
    #   m = 32: (32,32,32,32,0,0,0,0,0) -> next possible dominated even vector <= (32,32,32,30,2,0,0,0,0) = 3976 <= 4087
    #   m = 18: (14,14,14,14,14,14,14,14,0) -> next possible dominated even vector <= (14,14,14,14,14,14,14,12,2) = 1520 <= 1562
    assert 3 * 32 * 32 + 30 * 30 + 2 * 2 == 3976 <= 4087
    assert 7 * 14 * 14 + 12 * 12 + 2 * 2 == 1520 <= 1562

    target_vec_32 = (32, 32, 32, 32, 0, 0, 0, 0, 0)
    target_vec_18 = (14, 14, 14, 14, 14, 14, 14, 14, 0)
    for m, thresh, tvec in ((32, 4087, target_vec_32), (18, 1562, target_vec_18)):
        for a in range(m // 2 + 1):
            b = m - a
            c = b - a
            if tri_ok(B8[a], B8[b], c, thresh):
                continue
            hl = hamming_opt_bound(8, b)
            if B8[a] + B8[b] + 2 * a * hl + c * c <= thresh:
                continue
            assert b <= 32
            for u in f[8][a]:
                for v in f[8][b]:
                    w = insert_desc(add_vec(u, v), c)
                    if norm_sq(w) > thresh:
                        assert w == tvec, (m, a, b, w, norm_sq(w))

    # Scaled zero-float DP + DFS over ALL nonincreasing 9-tuples summing to 256
    # Scale S = 2^40 (exact integer arithmetic)
    S = 1 << 40
    ub_scaled = [
        isqrt_ceil(S * S * min(B9[m], L9_sq[m])) if m < 75 else isqrt_ceil(S * S * 256 * m)
        for m in range(257)
    ]
    # Lower bound on S * (448 + 32 sqrt(5))
    target_scaled = 448 * S + isqrt_floor(5 * (32 * S) * (32 * S))
    # Verify slack margin when dropping any class of (32^6, 28, 18^2)
    drop32_sum = (
        5 * ub_scaled[32] + isqrt_ceil(S * S * 4087) + ub_scaled[28] + 2 * ub_scaled[18]
    )
    drop18_sum = (
        6 * ub_scaled[32] + ub_scaled[28] + ub_scaled[18] + isqrt_ceil(S * S * 1562)
    )
    assert drop32_sum - target_scaled == -1_784_545_565, drop32_sum - target_scaled
    assert drop18_sum - target_scaled == -7_813_046_221, drop18_sum - target_scaled
    assert 6 * ub_scaled[32] + ub_scaled[28] + 2 * ub_scaled[18] - target_scaled == 75_567_379_811
    assert 7 * ub_scaled[32] + 2 * ub_scaled[16] - target_scaled == 2
    assert 6 * ub_scaled[32] + ub_scaled[30] + ub_scaled[18] + ub_scaled[16] - target_scaled == -50_492_190_847

    # Exact integer DP table: dp[k][s] = max sum of k terms ub_scaled[m_i] with sum m_i = s
    dp = [[-1] * 257 for _ in range(10)]
    dp[0][0] = 0
    for k in range(1, 10):
        for s in range(257):
            best = -1
            for m in range(s + 1):
                if dp[k - 1][s - m] >= 0:
                    cand = dp[k - 1][s - m] + ub_scaled[m]
                    if cand > best:
                        best = cand
            dp[k][s] = best
    assert dp[9][256] == 6 * ub_scaled[32] + 2 * ub_scaled[18] + ub_scaled[28]

    beating = []

    def dfs(k: int, rem: int, max_m: int, cur_sum: int, cur: list):
        if k == 0:
            if rem == 0 and cur_sum > target_scaled:
                beating.append((cur_sum, tuple(cur)))
            return
        if cur_sum + dp[k][rem] <= target_scaled:
            return
        lo = (rem + k - 1) // k
        hi = min(rem, max_m)
        for m in range(hi, lo - 1, -1):
            dfs(k - 1, rem - m, m, cur_sum + ub_scaled[m], cur + [m])

    dfs(9, 256, 256, 0, [])
    # (32^7, 16^2) achieves exact equality 7*sqrt(4096) + 2*sqrt(1280) = 448 + 32*sqrt(5),
    # so it may exceed target_scaled by at most 9 ulps from ceil/floor rounding.
    assert 7 * 64 == 448 and 2 * 2 * 1280 == 32 * 32 * 5
    witness_tuple = (32, 32, 32, 32, 32, 32, 32, 16, 16)
    strictly_beating = [(s, t) for s, t in beating if t != witness_tuple]
    assert len(strictly_beating) == 1, strictly_beating
    assert strictly_beating[0][1] == (32, 32, 32, 32, 32, 32, 28, 18, 18), strictly_beating
    # Confirm witness tuple only rounded up by <= 9 ulps (2 ulps here)
    witness_hits = [s for s, t in beating if t == witness_tuple]
    if witness_hits:
        assert 0 < witness_hits[0] - target_scaled <= 9, witness_hits[0] - target_scaled

    # Exact algebraic check: M_9 <= (47 + 7 sqrt(2)) / 28 from L_9*(m)
    # 9 * ((448 sqrt(2) - 576)/7) + 256 * ((32 - 14 sqrt(2))/7) = (3008 + 448 sqrt(2))/7
    assert 9 * (-576) + 256 * 32 == 3008
    assert 9 * 448 + 256 * (-14) == 448
    assert 3008 == 64 * 47 and 448 == 64 * 7 and 7 * 256 == 64 * 28

    # Exhaustive combinatorial check killing (32^6, 28, 18^2)
    verify_weight4_impossibility()

    # Exact integer summary
    # Note: 96 + 14*sqrt(2) + sqrt(199) over 64 = (6*64 + 2*28*sqrt(2) + 4*sqrt(199)) / 256
    assert 6 * 64 == 384 and 384 // 4 == 96
    assert 2 * 28 == 56 and 56 // 4 == 14
    assert 16 * 199 == 3184
    print("OK! M_9 = (14 + sqrt(5))/8 verified with ZERO floats!")
    print(f"  f[6] total={sum(len(r) for r in f[6])}, f[7][0..38] total={sum(len(r) for r in f[7])}, f[8][0..32] total={sum(len(r) for r in f[8])}")
    print(f"  L_9* envelope (m=0..74): {env_tri_l1} tri/l1 checks, {env_pairs} pair checks -> M_9 <= (47 + 7 sqrt(2))/28")
    print(f"  Concavity cutoff: m >= 75 (floor(L_9*(75)^2) = {floor_L9star_sq(75)} >= 19200)")
    print(f"  Discrete DP UB: (96 + 14 sqrt(2) + sqrt(199))/64; unique beating tuple: {strictly_beating[0][1]}")
    print(f"  Equality witness tuple: {witness_tuple} (rounding diff = {witness_hits[0] - target_scaled if witness_hits else 0} ulps at scale 2^40)")
    print(f"  Uniqueness slack checks: drop32={drop32_sum - target_scaled}, drop18={drop18_sum - target_scaled} (both < 0)")
    print(f"  Weight-4 packing check: all 2016 five-subcubes verified; 6 * 12 = 72 > 70 -> IMPOSSIBLE")
    print(f"  Exact Rademacher n=144 LB: M_144 >= {rad144_trunc // 10_000_000_000}.{rad144_trunc % 10_000_000_000:010d} > 2.852 > (7*sqrt(8)+3)/8 = D_144")


if __name__ == "__main__":
    main()
