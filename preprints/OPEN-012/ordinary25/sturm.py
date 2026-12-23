from math import gcd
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


