"""Exact certificate for (a,c)=(4,7) via moving rational test points."""
from ast import literal_eval
from math import comb
from pathlib import Path
from check import multiplier
from tail import homogeneous
from thresholds import positive

A, D, R, START = 4, 3, 120, 400
N = A + 1 + R
SCALE = 10**7


def shifted(p):
    # Newton expansion in the reversed index j=p-k, evaluated at 1-u.
    values = [multiplier(p,p+D,A,R,p-j) for j in range(N+1)]
    h = []
    for i in range(N+1):
        h.append((-1)**i * comb(p,i) * values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return h


def signs(p,grid):
    h = shifted(p)
    yield -h[-1]
    yield -homogeneous(h,-5,4)
    yield h[0]
    for i,(v,s) in enumerate(grid,1):
        yield (-1)**i * homogeneous(h,v,SCALE*p+s)


def main():
    grid = literal_eval(Path(__file__).with_name('grid47.txt').read_text())
    if len(grid) != N-3:
        raise ValueError('grid length')
    last_v = last_w = 0
    for v,s in grid:
        w = SCALE*START+s
        if type(v) is not int or type(s) is not int or w<=0 or v<=last_v:
            raise ValueError('point or slope')
        if last_v and v*last_w <= last_v*w:
            raise ValueError('order at 400')
        last_v,last_w = v,w
    rows = [list(signs(p,grid)) for p in range(START,START+N+A+1)]
    for i,column in enumerate(zip(*rows,strict=True)):
        if not positive(column):
            raise ValueError(('sign',i))
    print('PASS a=4 d=3 r=120 p>=400, 125 sign changes')


if __name__ == '__main__':
    main()
