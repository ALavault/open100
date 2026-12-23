"""Reconstruct the truncations by interpolation from binomial values.
Run with standard Python 3 and assertions enabled."""
from math import comb as C, factorial as f
from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError('Assertions required')
J=26
def trunc(m,d,X,r):
    return Q(sum((-1)**j*(C(m,j)*C(m+d,j+d)-
                (C(m-5,j-6)*C(m+d+5,j+d+6) if j>=6 else 0))
                *X**(j-r)*m**(2*J-2*j)*f(j)//f(j-r)
                for j in range(r,J+1)),C(m+d,d))
def interpolate(vals):
    # Newton forward interpolation at integers 0,...,52.
    poly=[Q(0)]*len(vals)
    base=[1]
    for i in range(len(vals)):
        for k,b in enumerate(base):
            poly[k]+=vals[0]*b/f(i)
        vals=[v-u for u,v in zip(vals,vals[1:])]
        base=[a-i*b for a,b in zip([0]+base,base+[0])]
    return poly
def mul(A,B):
    out=[Q(0)]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            out[i+j]+=a*b
    return out
for d,M,X in [(1,44,54),(2,45,65)]:
    T=[];E=[]
    for r in range(3):
        V=interpolate([trunc(m,d,X,r) for m in range(M,M+2*J+1)])
        assert all(abs(v)<C(2*J,i)*M**(2*J-i) for i,v in enumerate(V))
        assert 2*X<=(J+2-r)*(J+2+d)
        T.append(V)
        E.append(Q(2*f(d)*X**(J+1-r),f(J+1-r)*f(J+1+d)))
    err=2*E[1]+E[1]**2+E[0]+E[2]+E[0]*E[2]
    neg=[(b-a)/ (C(4*J,i)*M**(4*J-i))-err
         for i,(a,b) in enumerate(zip(mul(T[1],T[1]),mul(T[0],T[2])))]
    assert len(neg)==105 and min(neg)>Q(382002 if d==1 else 1804,10**12)
    print('PASS d =',d,'m >=',M,'X =',X,'margin >',int(min(neg)*10**12),'/ 10^12')
