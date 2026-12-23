#define MAXN 24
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
