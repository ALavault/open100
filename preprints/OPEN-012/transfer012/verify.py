from math import comb as C
from fractions import Fraction as T
from functools import cache
from test import poly
assert __debug__
def run(p,q,r):
    m=min(q+1,r)
    d=p+min(q,r)
    @cache
    def F(s,k):
        if k>q or s>p:return 0
        return sum(C(r,s-j)*C(q,k+j)*C(r+j-1,j) for j in range(s+1))
    @cache
    def f(s,k):
        if s>p or k>min(q,r):return 0
        if r<=q:return T(F(s,k))
        a=T(r*(q+1-k),(q+1)*(r-k))*sum(C(q+1,s-j)*C(r-1,k+j)*C(q+j,j) for j in range(s+1))
        assert a*C(m,k)==F(s,k)*C(r,k)
        return a
    c=[0]*(d+1)
    count=0
    for s in range(p+1):
        for k in range(min(r,q)+1):
            c[s+k]+=F(s,k)*C(p,s)*C(r,k)
            u,v=p-s,m-k
            if u+v<2:continue
            g=f(s,k); a=f(s+1,k); b=f(s,k+1)
            z=T(u+v-1,u+v)
            if a:
                A=z-T(u-1,u)*g*f(s+2,k)/a**2
                assert A>0
            if b:
                B=z-T(v-1,v)*g*f(s,k+2)/b**2
                assert B>0
            if a and b:
                L=g*f(s+1,k+1)/(a*b)
                assert 0<L<1 and A*B>(z-L)**2
            count+=1
    assert tuple(c)==poly((p+1,)+(1,)*(r-1)+(q+1,),True)
    assert all(c[j]**2*j*(d-j)>c[j-1]*c[j+1]*(j+1)*(d-j+1) for j in range(1,d))
    return count
n=h=0
for q in range(1,13):
 for p in range(q+1):
  for r in range(1,18):
   h+=run(p,q,r);n+=1
for p,q,r in [(15,16,16),(15,15,16),(17,20,45),(20,21,89),(20,50,45),(16,16,120)]:
 h+=run(p,q,r);n+=1
print(n,'shapes;',h,'quadratic derivative tests')
