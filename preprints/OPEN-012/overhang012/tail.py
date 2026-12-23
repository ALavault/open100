"""Independent integer tail verification by forward differences at p=b.

No polynomial content removal, root finding or arithmetic over floats.
"""
from ast import literal_eval
from math import comb
from pathlib import Path
from check import multiplier

ROOT = Path(__file__).resolve().parent
CASES = literal_eval(next(line.split("=", 1)[1].strip().rstrip(";")
                          for line in (ROOT / "model.gp").read_text().splitlines()
                          if line.startswith("cases012 =")))
GRIDS = literal_eval((ROOT / "points.txt").read_text())


def homogeneous(coef, x, den):
    """den^n H(x/den) by homogeneous Horner evaluation."""
    y = coef[-1]
    factor = den
    for v in reversed(coef[:-1]):
        y = y*x + v*factor
        factor *= den
    return y


def signed_values(p, a, d, r, grid):
    n = a+1+r
    vals = [multiplier(p, p+d, a, r, k) for k in range(n+1)]
    h = []
    for i in range(n+1):
        h.append(comb(p, i)*vals[0])
        vals = [v-u for u, v in zip(vals, vals[1:])]
    yield (-1)**n*h[-1]
    yield -homogeneous(h, -2, 2*a-2+d)
    yield h[0]
    yield sum(h)
    den = 10**10 * p
    for i, v in enumerate(grid, 1):
        yield (-1)**i * homogeneous(h, den+v, den)


def check_column(vals):
    if vals[0] <= 0:
        raise ValueError("nonpositive initial value")
    while len(vals)>1:
        vals = [v-u for u, v in zip(vals, vals[1:])]
        if vals[0] < 0:
            raise ValueError("negative forward difference")


def audit():
    if [(a,d) for a,d,r,b in CASES] != [(a,d) for a,m in ((3,8),(4,2),(5,0))
                                         for d in range(m+1)]:
        raise ValueError("wrong families")
    for (a,d,r,b), grid in zip(CASES, GRIDS, strict=True):
        n = a+1+r
        if not (b >= n and len(grid) == n-3 and all(type(v) is int and v > u
                for u,v in zip([0]+grid, grid))):
            raise ValueError("bad parameters or grid")
        # M(p,k) has p-degree <= 2a-1+r at fixed k. H_i adds at most i.
        # Homogenization at u=1+v/(10^10 p) multiplies by a degree-n
        # polynomial for every i. Use a conservative uniform bound.
        bound = 2*a-1+r+2*n
        rows = [list(signed_values(p,a,d,r,grid)) for p in range(b,b+bound+1)]
        for col in zip(*rows, strict=True):
            check_column(col)
        print(f"PASS a={a} d={d} p>={b} signs={n+1} bound={bound}",flush=True)


if __name__ == "__main__":
    audit()
