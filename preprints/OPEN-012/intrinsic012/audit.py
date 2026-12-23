from math import comb as C
from fractions import Fraction as T
assert __debug__
def slack(a,b,q,r):
    X=T(a*(q+a-1),q); Y=T((b+1)*(r-b),r)
    return ((a+b)**2-2*X*Y+X+Y-1)*q*r
def check(q,r,s,k):
    n=s+k+1; L=r-k-1
    def A(j,i):return C(q+j-i,q)*C(q+1,i) if j>=i else 0
    def B(j,i):return C(r-1,j-i) if j>=i else 0
    def W(i,j):return A(s,i)*A(s+1,j)*B(n,i)*B(n+1,j)
    def E(i,j):return L**2*(A(s,i)*A(s+1,j)-A(s+1,i)*A(s,j))*(B(n,i)*B(n+1,j)-B(n+1,i)*B(n,j))-W(i,j)-W(j,i)
    val=0
    for i in range(s+1):
        a=s+1-i;b=L-a
        for j in range(i+1,s+2):
            assert E(i,j)>=0
            val+=E(i,j)
        val-=W(i,i)
        if W(i,i):
            U=slack(a,b,q,r)*(q+1-i)/((q+a-1)*(b+1)*(i+1)*(q+a)*b)
            V=slack(a+1,b-1,q,r)*i/((a+1)*(r-b+1)*(q+2-i)*a*(r-b))
            assert U*W(i,i)==E(i,i+1)
            assert V*W(i,i)==(E(i-1,i) if i else 0)
            if L>=12:assert U+V>=2
    assert val>=0
    return 1
print('Minor decomposition checks:',sum(check(q,r,s,k) for q in range(2,18) for r in (q+1,q+3,2*q,3*q+5) for s in range(q+1) for k in range(q-1)))
