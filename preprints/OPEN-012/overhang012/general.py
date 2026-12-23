"""Exact Jacobi cutoff certificates. See GENERAL.md for the degree bounds."""
from fractions import Fraction
from math import comb, factorial, perm

from thresholds import certify, positive


def multiplier(a, d, p, x):
    """Coefficients in z of D*(x+z)^(a-1)*Q_a(L/(x+z))."""
    r, s, den = [-p], [-2*p, p*(d+2)], p+d+2
    for j in range(1, a):
        h = d+2*j+1
        lam = (p-j-1)*(p+d+j+2)
        den *= (p-j+1)*(p+d+j+2)
        r = [lam*u+h*w for u,w in zip(r+[0], s)]
        s = [(lam+2*h)*u-(h+1)*w for u,w in zip(s+[0], [0]+r)]
    r[0] += den
    L = p*(p+d+1)
    return [sum(r[i]*L**i*comb(a-1-i,j)*x**(a-1-i-j) for i in range(a-j))
            for j in range(a)]


def derivative(p, d, x, k, order):
    """Cleared Taylor sum for F^(k)(x/(L+x))/F^(k)(0), by Horner."""
    den = p*(p+d+1)+x
    num = 1
    for j in range(order, 0, -1):
        m = order+1-j
        num = (den**m*perm(order,m)*perm(d+k+order,m)
               - num*x*(p-k-j+1)*(p+d+k+j))
    return num


def sample(p, d, x, a, order):
    L = p*(p+d+1)
    total = 0
    for j in range(order+1):
        coeff = comb(p,j)*comb(p+d,j+d)
        if j >= a:
            coeff -= comb(p-a+1,j-a)*comb(p+d+a-1,j+d+a)
        total += (-x)**j*L**(order-j)*coeff
    return Fraction(total, comb(p+d,d))


def cutoff(a, d, start, x, points, loss):
    order = 40
    if not (1 <= a < start and d >= 0 and start >= order and
            0 < x < 32**2 and 2*x <= (order+2)*(order+2+d) and
            all(0 < t <= x for t in points) and sorted(set(points)) == list(points)):
        raise ValueError('invalid range or tail bound')
    rows = [multiplier(a,d,p,x) for p in range(start,start+4*a-2)]
    if not all(positive(column) for column in zip(*rows)):
        raise ValueError(('multiplier',a,d,x))
    signs = []
    for k in range(1, x-d):
        for sign, length in [(1,31), (-1,32)]:
            if positive([sign*derivative(p,d,x,k,length)
                         for p in range(start,start+2*length+1)]):
                signs.append(sign)
                break
        else:
            raise ValueError(('derivative',a,d,x,k))
    signs.append(1)
    m = sum(u != v for u,v in zip(signs,signs[1:]))
    if m >= start or m-len(points) != loss or loss < 0 or loss % 2:
        raise ValueError(('variation count',m))
    for i,t in enumerate(points,1):
        err = Fraction(2*factorial(d)*t**(order+1),
                       factorial(order+1)*factorial(order+1+d))
        if not positive([(-1)**i*sample(p,d,t,a,order)-err*(p*(p+d+1))**order
                         for p in range(start,start+2*order+1)]):
            raise ValueError(('sample',a,d,t))
    print(f'PASS ({a},{a+d}) p>={start} m={m} distinct negative roots >= p-{loss}')


if __name__ == '__main__':
    for args in [(4,0,50,15,[4,12],0), (4,1,50,20,[6,17],0),
                 (4,2,50,28,[10,23],0), (4,3,50,36,[14,30],0),
                 (5,0,50,32,[4,12,24],0), (5,1,268,42,[7],2),
                 (6,0,60,50,[4,12],2), (6,1,44,68,[7,17],2),
                 (6,2,45,83,[10,24],2), (7,0,60,88,[4,12,24],2)]:
        cutoff(*args)
    for args in [(6,0,43,60), (6,1,54,44), (6,2,65,45), (7,0,68,60)]:
        certify(*args)
