"""Exact forward-difference certificates for reversed natural descent polynomials."""
from math import comb, factorial, perm
from fractions import Fraction as Q


def positive(values):
    if values[0] <= 0:
        return False
    while len(values) > 1:
        values = [b-a for a,b in zip(values, values[1:])]
        if values[0] < 0:
            return False
    return True


def jets(p,a,d,x,J):
    # Return p^(2J) times each truncated derivative at -x.
    sums = [0,0,0]
    for j in range(J+1):
        coeff = comb(p,j)*comb(p+d,j+d)
        if j >= a:
            coeff -= comb(p-a+1,j-a)*comb(p+d+a-1,j+d+a)
        for k in range(min(2,j)+1):
            sums[k] += (-1)**j*perm(j,k)*coeff*x**(j-k)*p**(2*(J-j))
    return [Q(v,comb(p+d,d)) for v in sums]


def certify(a,d,x,start,J=40):
    if not (start >= J >= a > 0 and d >= 0 and 0 < 2*x <= J*(J+2+d)):
        raise ValueError('tail ratio')
    eps = [Q(2*factorial(d)*x**(J+1-k),factorial(J+1-k)*factorial(J+1+d))
           for k in range(3)]
    E = 2*eps[1]+eps[1]**2+eps[0]+eps[2]+eps[0]*eps[2]
    ps = range(start,start+4*J+1)
    data = [jets(p,a,d,x,J) for p in ps]
    for k in range(3):
        for sign in (-1,1):
            if not positive([p**(2*J)+sign*z[k] for p,z in zip(ps,data)]):
                raise ValueError('truncated derivative bound')
    gap = [z[0]*z[2]-z[1]**2-E*p**(4*J) for p,z in zip(ps,data)]
    if not positive(gap):
        raise ValueError(('Turan gap',a,d,x,start,float(gap[0]/start**(4*J))))
    print(f'PASS a={a} d={d} p>={start} X={x} J={J}')


if __name__ == '__main__':
    certify(5,1,Q('32.261'),268)
    certify(4,4,Q('37.873'),964)
    certify(3,14,Q('103.853'),805)
