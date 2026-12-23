/*
 * sweep_connected_19.c
 *
 * Exhaustive exact sweep of ordinary descent polynomials W_{lambda/mu}(t)
 * over all canonical connected skew shapes of size 1 <= n <= 19 (modulo
 * conjugation and 180-degree rotation).
 *
 * Method (zero floating-point arithmetic):
 *   1. Enumerate every connected skew shape of size n via row widths
 *      (w_0, ..., w_{l-1}) and adjacent overlaps (o_0, ..., o_{l-2}),
 *      retaining the lexicographically minimal representative of each
 *      <rotation, conjugation> orbit (which minimizes row count l <= cols).
 *   2. Compute s_{lambda/mu}(1^{m+1}) for 0 <= m <= n via the exact
 *      Jacobi-Trudi determinant modulo two 61-bit primes
 *        p1 = 2^61 - 1,  p2 = 2^61 - 45
 *      and reconstruct into exact unsigned 128-bit integers by CRT
 *      (for n <= 19, m <= 19, 0 <= s_{lambda/mu}(1^{m+1}) <= 20^19 < 5.25e24,
 *      far below p1 * p2 > 5.31e36).
 *   3. Recover W_{lambda/mu}(t) = (1 - t)^{n+1} sum_{m=0}^n s(1^{m+1}) t^m mod t^{n+1}
 *      in exact signed 128-bit integers, verify nonnegativity and W_n = 0,
 *      and strip initial zero coefficients to obtain the reduced polynomial
 *      W_hat(t) = t^{-nu(W)} W(t).
 *   4. Certify squarefreeness and exact real-root count of W_hat(t) using an
 *      exact primitive integer Sturm sequence in GMP (mpz_t), keeping all
 *      scaling multipliers strictly positive so Sturm sign signs are exact.
 *
 * Build:
 *   gcc -O3 -Wall -Wextra -fopenmp sweep_connected_19.c -lgmp -o sweep_connected_19
 * Run:
 *   ./sweep_connected_19 [max_n] [--check]   (default max_n = 19)
 *   Pass --check to assert all Table 1 counts (total, canonical, non_sqfree=0,
 *   and counterexample orbit counts) and exit nonzero on any discrepancy.
 */

#include <gmp.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 19
#define MAXB 64

static const uint64_t P1 = (1ULL << 61) - 1ULL;        /* 2305843009213693951 */
static const uint64_t P2 = (1ULL << 61) - 45ULL;       /* 2305843009213693907 */
static const uint64_t INV_P1_MOD_P2 = 1100515981670172092ULL; /* P1^{-1} mod P2 */

static uint64_t binom_p1[MAXB][MAXB];
static uint64_t binom_p2[MAXB][MAXB];
static int64_t binom_z[MAXN + 2][MAXN + 2];

static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t p) {
    return (uint64_t)(((__uint128_t)a * (__uint128_t)b) % p);
}

static uint64_t powmod(uint64_t a, uint64_t e, uint64_t p) {
    uint64_t r = 1;
    a %= p;
    while (e > 0) {
        if (e & 1) r = mulmod(r, a, p);
        a = mulmod(a, a, p);
        e >>= 1;
    }
    return r;
}

static void init_tables(void) {
    for (int i = 0; i < MAXB; i++) {
        binom_p1[i][0] = 1;
        binom_p2[i][0] = 1;
        for (int j = 1; j <= i; j++) {
            uint64_t v1 = binom_p1[i - 1][j - 1] + binom_p1[i - 1][j];
            if (v1 >= P1) v1 -= P1;
            binom_p1[i][j] = v1;

            uint64_t v2 = binom_p2[i - 1][j - 1] + binom_p2[i - 1][j];
            if (v2 >= P2) v2 -= P2;
            binom_p2[i][j] = v2;
        }
    }
    for (int i = 0; i <= MAXN + 1; i++) {
        binom_z[i][0] = 1;
        for (int j = 1; j <= i; j++) {
            binom_z[i][j] = binom_z[i - 1][j - 1] + binom_z[i - 1][j];
        }
    }
    /* Verify CRT inverse at runtime */
    if (mulmod(P1 % P2, INV_P1_MOD_P2, P2) != 1ULL) {
        fprintf(stderr, "FATAL: CRT inverse check failed\n");
        exit(1);
    }
}

typedef struct {
    int l;
    int w[MAXN];
    int o[MAXN]; /* length l-1 */
} Shape;

static void shape_to_lam_mu(const Shape *s, int lam[MAXN], int mu[MAXN]) {
    int l = s->l;
    mu[l - 1] = 0;
    lam[l - 1] = s->w[l - 1];
    for (int r = l - 2; r >= 0; r--) {
        mu[r] = lam[r + 1] - s->o[r];
        lam[r] = mu[r] + s->w[r];
    }
}

static void rotate_shape(const Shape *s, Shape *out) {
    int l = s->l;
    out->l = l;
    for (int i = 0; i < l; i++) out->w[i] = s->w[l - 1 - i];
    for (int i = 0; i < l - 1; i++) out->o[i] = s->o[l - 2 - i];
}

static void transpose_shape(const Shape *s, Shape *out) {
    int lam[MAXN], mu[MAXN];
    shape_to_lam_mu(s, lam, mu);
    int C = lam[0];
    int lam_t[MAXN], mu_t[MAXN];
    for (int c = 0; c < C; c++) {
        int lt = 0, mt = 0;
        for (int r = 0; r < s->l; r++) {
            if (lam[r] > c) lt++;
            if (mu[r] > c) mt++;
        }
        lam_t[c] = lt;
        mu_t[c] = mt;
    }
    out->l = C;
    for (int c = 0; c < C; c++) out->w[c] = lam_t[c] - mu_t[c];
    for (int c = 0; c < C - 1; c++) out->o[c] = lam_t[c + 1] - mu_t[c];
}

static int cmp_shape(const Shape *a, const Shape *b) {
    if (a->l != b->l) return (a->l < b->l) ? -1 : 1;
    for (int i = 0; i < a->l; i++) {
        if (a->w[i] != b->w[i]) return (a->w[i] < b->w[i]) ? -1 : 1;
    }
    for (int i = 0; i < a->l - 1; i++) {
        if (a->o[i] != b->o[i]) return (a->o[i] < b->o[i]) ? -1 : 1;
    }
    return 0;
}

/* Returns orbit size (1, 2, or 4) if s is canonical, or 0 if not canonical. */
static int canonical_orbit_size(const Shape *s) {
    Shape r, t, rt;
    rotate_shape(s, &r);
    if (cmp_shape(&r, s) < 0) return 0;
    transpose_shape(s, &t);
    if (cmp_shape(&t, s) < 0) return 0;
    rotate_shape(&t, &rt);
    if (cmp_shape(&rt, s) < 0) return 0;

    int uniq = 1;
    const Shape *arr[4] = {s, &r, &t, &rt};
    for (int i = 1; i < 4; i++) {
        int seen = 0;
        for (int j = 0; j < i; j++) {
            if (cmp_shape(arr[i], arr[j]) == 0) {
                seen = 1;
                break;
            }
        }
        if (!seen) uniq++;
    }
    return uniq;
}

static uint64_t det_mod(int l, uint64_t A[MAXN][MAXN], uint64_t p) {
    uint64_t det = 1;
    for (int i = 0; i < l; i++) {
        int piv = -1;
        for (int r = i; r < l; r++) {
            if (A[r][i] != 0) {
                piv = r;
                break;
            }
        }
        if (piv == -1) return 0;
        if (piv != i) {
            for (int c = i; c < l; c++) {
                uint64_t tmp = A[i][c];
                A[i][c] = A[piv][c];
                A[piv][c] = tmp;
            }
            det = (det == 0) ? 0 : (p - det);
        }
        uint64_t diag = A[i][i];
        det = mulmod(det, diag, p);
        if (i + 1 < l) {
            uint64_t inv = powmod(diag, p - 2, p);
            for (int r = i + 1; r < l; r++) {
                uint64_t f = A[r][i];
                if (f == 0) continue;
                uint64_t mul = mulmod(f, inv, p);
                for (int c = i + 1; c < l; c++) {
                    uint64_t sub = mulmod(mul, A[i][c], p);
                    A[r][c] = (A[r][c] >= sub) ? (A[r][c] - sub) : (A[r][c] + p - sub);
                }
            }
        }
    }
    return det;
}

static void compute_descent_poly(const Shape *s, int n, __int128 W[MAXN + 1]) {
    int lam[MAXN], mu[MAXN];
    shape_to_lam_mu(s, lam, mu);
    int l = s->l;

    __uint128_t S[MAXN + 1];
    uint64_t A1[MAXN][MAXN], A2[MAXN][MAXN];

    for (int m = 0; m <= n; m++) {
        for (int i = 0; i < l; i++) {
            for (int j = 0; j < l; j++) {
                int k = lam[i] - mu[j] - i + j;
                if (k < 0) {
                    A1[i][j] = 0;
                    A2[i][j] = 0;
                } else if (k == 0) {
                    A1[i][j] = 1;
                    A2[i][j] = 1;
                } else {
                    int N = m + k;
                    A1[i][j] = binom_p1[N][k];
                    A2[i][j] = binom_p2[N][k];
                }
            }
        }
        uint64_t d1 = det_mod(l, A1, P1);
        uint64_t d2 = det_mod(l, A2, P2);
        uint64_t d1_mod_p2 = d1 % P2;
        uint64_t diff = (d2 >= d1_mod_p2) ? (d2 - d1_mod_p2) : (d2 + P2 - d1_mod_p2);
        uint64_t t = mulmod(diff, INV_P1_MOD_P2, P2);
        S[m] = (__uint128_t)d1 + (__uint128_t)P1 * (__uint128_t)t;
    }

    for (int k = 0; k <= n; k++) {
        __int128 acc = 0;
        for (int j = 0; j <= k; j++) {
            __int128 term = (__int128)binom_z[n + 1][j] * (__int128)S[k - j];
            if (j & 1) acc -= term;
            else acc += term;
        }
        W[k] = acc;
    }
}

/* ---------- Exact primitive integer GMP Sturm sequence ---------- */

typedef struct {
    int deg;
    mpz_t c[MAXN + 1];
} ZPoly;

static void zpoly_init(ZPoly *p) {
    p->deg = -1;
    for (int i = 0; i <= MAXN; i++) mpz_init(p->c[i]);
}

static void zpoly_clear(ZPoly *p) {
    for (int i = 0; i <= MAXN; i++) mpz_clear(p->c[i]);
}

static void zpoly_trim(ZPoly *p) {
    while (p->deg >= 0 && mpz_sgn(p->c[p->deg]) == 0) p->deg--;
}

/* Divide by strictly positive content gcd(|c_i|), preserving all signs. */
static void zpoly_prim_pos(ZPoly *p, mpz_t g) {
    zpoly_trim(p);
    if (p->deg < 0) return;
    mpz_set_ui(g, 0);
    for (int i = 0; i <= p->deg; i++) {
        if (mpz_sgn(p->c[i]) != 0) {
            mpz_gcd(g, g, p->c[i]); /* mpz_gcd is always >= 0 */
            if (mpz_cmp_ui(g, 1) == 0) return;
        }
    }
    if (mpz_cmp_ui(g, 1) > 0) {
        for (int i = 0; i <= p->deg; i++) {
            mpz_divexact(p->c[i], p->c[i], g);
        }
    }
}

/*
 * Exact positive-multiplier pseudo-remainder:
 * computes r such that M * a = Q * b + r with M > 0 and deg(r) < deg(b).
 */
static void zpoly_prem_pos(ZPoly *r, const ZPoly *a, const ZPoly *b,
                           mpz_t g, mpz_t ma, mpz_t qb, mpz_t tmp) {
    r->deg = a->deg;
    for (int i = 0; i <= a->deg; i++) mpz_set(r->c[i], a->c[i]);
    zpoly_trim(r);

    int db = b->deg;
    mpz_t abs_lb;
    mpz_init(abs_lb);
    mpz_abs(abs_lb, b->c[db]);
    int sgn_lb = mpz_sgn(b->c[db]); /* +1 or -1 */

    while (r->deg >= db) {
        int dr = r->deg;
        int shift = dr - db;
        if (mpz_sgn(r->c[dr]) == 0) {
            r->deg--;
            continue;
        }
        mpz_gcd(g, r->c[dr], abs_lb);   /* g > 0 */
        mpz_divexact(ma, abs_lb, g);    /* ma > 0 strictly! */
        mpz_divexact(qb, r->c[dr], g);
        if (sgn_lb < 0) mpz_neg(qb, qb); /* so ma * r[dr] - qb * b[db] == 0 */

        for (int i = 0; i < dr; i++) {
            mpz_mul(r->c[i], r->c[i], ma);
        }
        mpz_set_ui(r->c[dr], 0);
        for (int j = 0; j < db; j++) {
            if (mpz_sgn(b->c[j]) != 0) {
                mpz_mul(tmp, qb, b->c[j]);
                mpz_sub(r->c[j + shift], r->c[j + shift], tmp);
            }
        }
        r->deg = dr - 1;
        zpoly_trim(r);
    }
    mpz_clear(abs_lb);
}

static void mpz_set_i128(mpz_t z, __int128 v) {
    int neg = 0;
    __uint128_t u;
    if (v < 0) {
        neg = 1;
        u = (__uint128_t)(-(v + 1)) + 1;
    } else {
        u = (__uint128_t)v;
    }
    uint64_t words[2];
    words[0] = (uint64_t)(u & 0xFFFFFFFFFFFFFFFFULL);
    words[1] = (uint64_t)(u >> 64);
    mpz_import(z, 2, -1, sizeof(uint64_t), 0, 0, words);
    if (neg) mpz_neg(z, z);
}

typedef struct {
    ZPoly f0, f1, f2;
    mpz_t g, ma, qb, tmp;
} SturmWorkspace;

static void sturm_ws_init(SturmWorkspace *ws) {
    zpoly_init(&ws->f0);
    zpoly_init(&ws->f1);
    zpoly_init(&ws->f2);
    mpz_init(ws->g);
    mpz_init(ws->ma);
    mpz_init(ws->qb);
    mpz_init(ws->tmp);
}

static void sturm_ws_clear(SturmWorkspace *ws) {
    zpoly_clear(&ws->f0);
    zpoly_clear(&ws->f1);
    zpoly_clear(&ws->f2);
    mpz_clear(ws->g);
    mpz_clear(ws->ma);
    mpz_clear(ws->qb);
    mpz_clear(ws->tmp);
}

/*
 * Tests exact squarefreeness and counts distinct real roots of p (of degree d)
 * over (-infty, +infty). Nonpositivity of all real roots (and strict negativity
 * of roots of W_hat) follows from the caller's check that all coefficients are
 * nonnegative with W_hat[0] > 0.
 * Sets *is_sqfree and returns distinct real root count (valid when *is_sqfree == 1).
 */
static int sturm_analyze(SturmWorkspace *ws, const __int128 coeffs[], int d, int *is_sqfree) {
    if (d <= 0) {
        *is_sqfree = 1;
        return 0;
    }
    if (d == 1) {
        *is_sqfree = 1;
        return 1;
    }

    ws->f0.deg = d;
    for (int i = 0; i <= d; i++) mpz_set_i128(ws->f0.c[i], coeffs[i]);
    zpoly_prim_pos(&ws->f0, ws->g);

    ws->f1.deg = d - 1;
    for (int i = 1; i <= d; i++) {
        mpz_mul_ui(ws->f1.c[i - 1], ws->f0.c[i], (unsigned long)i);
    }
    zpoly_prim_pos(&ws->f1, ws->g);

    int signs_neg[MAXN + 2];
    int signs_pos[MAXN + 2];
    int k = 0;

    int s0 = mpz_sgn(ws->f0.c[ws->f0.deg]);
    signs_pos[k] = s0;
    signs_neg[k] = (ws->f0.deg & 1) ? -s0 : s0;
    k++;

    int s1 = mpz_sgn(ws->f1.c[ws->f1.deg]);
    signs_pos[k] = s1;
    signs_neg[k] = (ws->f1.deg & 1) ? -s1 : s1;
    k++;

    ZPoly *prev = &ws->f0;
    ZPoly *curr = &ws->f1;
    ZPoly *next = &ws->f2;

    while (curr->deg > 0) {
        zpoly_prem_pos(next, prev, curr, ws->g, ws->ma, ws->qb, ws->tmp);
        if (next->deg < 0) {
            /* curr divides prev with deg(curr) > 0 => NOT squarefree */
            *is_sqfree = 0;
            return -1;
        }
        /* Negate remainder and divide by positive content */
        for (int i = 0; i <= next->deg; i++) mpz_neg(next->c[i], next->c[i]);
        zpoly_prim_pos(next, ws->g);

        int sn = mpz_sgn(next->c[next->deg]);
        signs_pos[k] = sn;
        signs_neg[k] = (next->deg & 1) ? -sn : sn;
        k++;

        ZPoly *tmp_p = prev;
        prev = curr;
        curr = next;
        next = tmp_p;
    }

    *is_sqfree = 1;
    int v_neg = 0, v_pos = 0;
    for (int i = 0; i < k - 1; i++) {
        if (signs_neg[i] * signs_neg[i + 1] < 0) v_neg++;
        if (signs_pos[i] * signs_pos[i + 1] < 0) v_pos++;
    }
    return v_neg - v_pos;
}

static void print_shape_lam_mu(const Shape *s) {
    int lam[MAXN], mu[MAXN];
    shape_to_lam_mu(s, lam, mu);
    printf("(");
    for (int i = 0; i < s->l; i++) printf("%s%d", i ? "," : "", lam[i]);
    printf(")/(");
    int first = 1;
    for (int i = 0; i < s->l; i++) {
        if (mu[i] > 0) {
            printf("%s%d", first ? "" : ",", mu[i]);
            first = 0;
        }
    }
    if (first) printf("0");
    printf(")");
}

/* ---------- Self-tests (planted failures + symmetry checks) ---------- */

static void run_selftests(void) {
    SturmWorkspace ws;
    sturm_ws_init(&ws);
    int sqf = 0, nr = 0;

    /* 1. 1 + t + t^2: sqfree, 0 real roots */
    __int128 p_cplx[3] = {1, 1, 1};
    nr = sturm_analyze(&ws, p_cplx, 2, &sqf);
    if (!sqf || nr != 0) { fprintf(stderr, "SELFTEST FAIL: 1+t+t^2\n"); exit(1); }

    /* 2. (1+t)^2 = 1 + 2t + t^2: NOT squarefree */
    __int128 p_dbl[3] = {1, 2, 1};
    nr = sturm_analyze(&ws, p_dbl, 2, &sqf);
    if (sqf) { fprintf(stderr, "SELFTEST FAIL: (1+t)^2\n"); exit(1); }

    /* 3. (1+t)(1+2t)(1+3t) = 1 + 6t + 11t^2 + 6t^3: sqfree, 3 real roots */
    __int128 p_rr[4] = {1, 6, 11, 6};
    nr = sturm_analyze(&ws, p_rr, 3, &sqf);
    if (!sqf || nr != 3) { fprintf(stderr, "SELFTEST FAIL: (1+t)(1+2t)(1+3t)\n"); exit(1); }

    /* 4. (15,9)/(7): W/t has deg 7, sqfree, 5 real roots */
    Shape s17 = { .l = 2, .w = {8, 9}, .o = {2} };
    __int128 W[MAXN + 1];
    compute_descent_poly(&s17, 17, W);
    __int128 expect[9] = {0, 56, 1008, 4704, 8820, 7056, 2352, 288, 9};
    for (int i = 0; i <= 8; i++) {
        if (W[i] != expect[i]) { fprintf(stderr, "SELFTEST FAIL: (15,9)/(7) coeff %d\n", i); exit(1); }
    }
    for (int i = 9; i <= 17; i++) {
        if (W[i] != 0) { fprintf(stderr, "SELFTEST FAIL: (15,9)/(7) high coeff %d\n", i); exit(1); }
    }
    nr = sturm_analyze(&ws, W + 1, 7, &sqf);
    if (!sqf || nr != 5) { fprintf(stderr, "SELFTEST FAIL: (15,9)/(7) Sturm\n"); exit(1); }

    /* 5. Check R(T(s)) == T(R(s)) on (15,9)/(7) */
    Shape r, t, rt, tr;
    rotate_shape(&s17, &r);
    transpose_shape(&s17, &t);
    rotate_shape(&t, &rt);
    transpose_shape(&r, &tr);
    if (cmp_shape(&rt, &tr) != 0) { fprintf(stderr, "SELFTEST FAIL: R(T) != T(R)\n"); exit(1); }

    sturm_ws_clear(&ws);
    printf("[PASS] Self-tests: Sturm (1+t+t^2, (1+t)^2, 3-root, (15,9)/(7)), CRT, R*T=T*R.\n");
}

/* Enumerate all compositions of n into positive parts */
typedef struct {
    int l;
    int w[MAXN];
} Comp;

static void gen_comps_rec(int rem, int depth, int cur[MAXN], Comp **list, size_t *cnt, size_t *cap) {
    if (rem == 0) {
        if (*cnt == *cap) {
            size_t new_cap = (*cap == 0) ? 1024 : (*cap * 2);
            Comp *tmp = (Comp *)realloc(*list, new_cap * sizeof(Comp));
            if (!tmp) {
                fprintf(stderr, "FATAL: out of memory allocating compositions\n");
                exit(1);
            }
            *list = tmp;
            *cap = new_cap;
        }
        (*list)[*cnt].l = depth;
        memcpy((*list)[*cnt].w, cur, depth * sizeof(int));
        (*cnt)++;
        return;
    }
    for (int x = 1; x <= rem; x++) {
        cur[depth] = x;
        gen_comps_rec(rem - x, depth + 1, cur, list, cnt, cap);
    }
}

typedef struct {
    uint64_t total_conn;
    uint64_t canon_orbits;
    uint64_t ce_count;
} ExpectedRow;

/* Expected exact Table 1 counts for 1 <= n <= 19 (all non_sqfree == 0). */
static const ExpectedRow EXPECTED[MAXN + 1] = {
    {0, 0, 0},
    {1, 1, 0},
    {2, 1, 0},
    {4, 2, 0},
    {9, 4, 0},
    {20, 7, 0},
    {46, 15, 0},
    {105, 31, 0},
    {242, 69, 0},
    {557, 150, 0},
    {1285, 341, 0},
    {2964, 765, 0},
    {6842, 1757, 0},
    {15793, 4004, 0},
    {36463, 9222, 0},
    {84187, 21176, 0},
    {194388, 48844, 0},
    {448847, 112509, 1},
    {1036426, 259677, 5},
    {2393208, 598988, 8}
};

typedef struct {
    Shape s;
    int nu;
    int deg;
    int nreal;
} Counterexample;

static void sweep_size(int n, int check_mode) {
    Comp *comps = NULL;
    size_t ncomps = 0, cap = 0;
    int cur[MAXN];
    gen_comps_rec(n, 0, cur, &comps, &ncomps, &cap);

    uint64_t total_conn = 0;
    uint64_t canon_orbits = 0;
    uint64_t orbit_sum = 0;
    uint64_t nonsqfree = 0;
    uint64_t ce_count = 0;

    Counterexample ces[256];
    int n_ces = 0;

    #pragma omp parallel reduction(+:total_conn,canon_orbits,orbit_sum,nonsqfree,ce_count)
    {
        SturmWorkspace ws;
        sturm_ws_init(&ws);
        __int128 W[MAXN + 1];
        __int128 What[MAXN + 1];

        #pragma omp for schedule(dynamic, 32)
        for (size_t ci = 0; ci < ncomps; ci++) {
            Shape s;
            s.l = comps[ci].l;
            memcpy(s.w, comps[ci].w, s.l * sizeof(int));

            int l = s.l;
            if (l == 1) {
                total_conn += 1;
                int osz = canonical_orbit_size(&s);
                if (osz > 0) {
                    canon_orbits += 1;
                    orbit_sum += (uint64_t)osz;
                    /* W = 1, trivial */
                }
                continue;
            }

            int maxo[MAXN];
            for (int i = 0; i < l - 1; i++) {
                maxo[i] = (s.w[i] < s.w[i + 1]) ? s.w[i] : s.w[i + 1];
                s.o[i] = 1;
            }

            while (1) {
                total_conn += 1;
                int osz = canonical_orbit_size(&s);
                if (osz > 0) {
                    canon_orbits += 1;
                    orbit_sum += (uint64_t)osz;

                    compute_descent_poly(&s, n, W);
                    if (W[n] != 0) {
                        fprintf(stderr, "FATAL: W[n] != 0 at n=%d\n", n);
                        exit(1);
                    }
                    int nu = -1, hi = -1;
                    for (int k = 0; k < n; k++) {
                        if (W[k] < 0) {
                            fprintf(stderr, "FATAL: negative W[%d] at n=%d\n", k, n);
                            exit(1);
                        }
                        if (W[k] > 0) {
                            if (nu == -1) nu = k;
                            hi = k;
                        }
                    }
                    if (nu == -1) {
                        fprintf(stderr, "FATAL: zero W at n=%d\n", n);
                        exit(1);
                    }
                    int deg = hi - nu;
                    for (int k = 0; k <= deg; k++) What[k] = W[nu + k];

                    int sqf = 0;
                    int nreal = sturm_analyze(&ws, What, deg, &sqf);
                    if (!sqf) {
                        nonsqfree += 1;
                    } else if (nreal < deg) {
                        ce_count += 1;
                        #pragma omp critical
                        {
                            if (n_ces < 256) {
                                ces[n_ces].s = s;
                                ces[n_ces].nu = nu;
                                ces[n_ces].deg = deg;
                                ces[n_ces].nreal = nreal;
                                n_ces++;
                            }
                        }
                    }
                }

                /* Advance odometer s.o[0..l-2] */
                int pos = l - 2;
                while (pos >= 0 && s.o[pos] == maxo[pos]) {
                    s.o[pos] = 1;
                    pos--;
                }
                if (pos < 0) break;
                s.o[pos]++;
            }
        }
        sturm_ws_clear(&ws);
    }

    if (orbit_sum != total_conn) {
        fprintf(stderr, "FATAL: orbit_sum (%llu) != total_conn (%llu) at n=%d\n",
                (unsigned long long)orbit_sum, (unsigned long long)total_conn, n);
        exit(1);
    }

    printf("n=%2d | total=%10llu | canon=%8llu | non_sqfree=%llu | counterexamples=%llu\n",
           n,
           (unsigned long long)total_conn,
           (unsigned long long)canon_orbits,
           (unsigned long long)nonsqfree,
           (unsigned long long)ce_count);

    for (int i = 0; i < n_ces; i++) {
        printf("     CE: ");
        print_shape_lam_mu(&ces[i].s);
        printf("  nu=%d  deg(W_hat)=%d  real_roots=%d\n",
               ces[i].nu, ces[i].deg, ces[i].nreal);
    }
    if (ce_count > 256) {
        printf("     (truncated display at 256 of %llu counterexamples)\n",
               (unsigned long long)ce_count);
    }
    if (check_mode) {
        if (nonsqfree != 0 ||
            total_conn != EXPECTED[n].total_conn ||
            canon_orbits != EXPECTED[n].canon_orbits ||
            ce_count != EXPECTED[n].ce_count) {
            fprintf(stderr, "CHECK FAIL at n=%d: got total=%llu canon=%llu nonsqf=%llu ce=%llu\n",
                    n,
                    (unsigned long long)total_conn,
                    (unsigned long long)canon_orbits,
                    (unsigned long long)nonsqfree,
                    (unsigned long long)ce_count);
            exit(1);
        }
    }
    fflush(stdout);
    free(comps);
}

int main(int argc, char **argv) {
    int max_n = MAXN;
    int check_mode = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--check") == 0) {
            check_mode = 1;
        } else {
            max_n = atoi(argv[i]);
            if (max_n < 1 || max_n > MAXN) {
                fprintf(stderr, "Usage: %s [1..%d] [--check]\n", argv[0], MAXN);
                return 1;
            }
        }
    }

    init_tables();
    run_selftests();

    double t0 = omp_get_wtime();
    printf("Running exact CRT + GMP Sturm sweep for 1 <= n <= %d (%d OpenMP threads%s)...\n",
           max_n, omp_get_max_threads(), check_mode ? ", --check" : "");
    for (int n = 1; n <= max_n; n++) {
        sweep_size(n, check_mode);
    }
    double t1 = omp_get_wtime();
    printf("Done in %.2f s.%s\n", t1 - t0, check_mode ? " [ALL TABLE 1 COUNTS VERIFIED]" : "");
    return 0;
}
