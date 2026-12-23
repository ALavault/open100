from math import factorial as f,comb as C
from fractions import Fraction as Q
def prod(seq):
    poly=[1]
    for i in seq:
        poly.append(0)
        for k in range(len(poly)-1,0,-1): poly[k]+=i*poly[k-1]
    return poly
def bounds(a,d,X,M,J=35):
    assert M>=J and 0<a<=J and X>0 and d>=0
    S=f(J)*f(J+d+a)
    pol=[[0]*(2*J+1) for r in range(3)]
    for j in range(J+1):
        A=prod([-i for i in range(j)]*2)
        B=prod([-i for i in range(j+1)]+[-i for i in range(a-1,j-1)]+list(range(d+1,d+a))) if j>=a else [0]*len(A)
        assert len(A)==len(B)
        for k,(u,v) in enumerate(zip(A,B)):
            z=u*(S//(f(j)*f(j+d)))-(v*(S//(f(j-a)*f(j+a+d))) if j>=a else 0)
            for r in range(3):
                if j>=r:pol[r][k]+=z*f(d)*(-1)**j*X**(j-r)*f(j)//f(j-r)
    out=[]
    for r,P in enumerate(pol):
        L=2*J
        # Bernstein coefficients on [0,1/M]
        V=[Q(c,S*M**k*C(L,k)) for k,c in enumerate(P)]
        H=[sum(C(i,k)*V[k] for k in range(i+1)) for i in range(L+1)]
        assert 2*X<=(J+2-r)*(J+2+d)
        eps=Q(2*f(d)*X**(J+1-r),f(J+1-r)*f(J+1+d))
        out.append((min(H)-eps,max(H)+eps))
    (l,h),(u,v),(s,t)=out
    return max(u*u,v*v)-min(l*s,l*t,h*s,h*t),out
if __name__=='__main__':
 for a,d,X in [(6,0,43),(6,1,55),(5,1,32),(4,4,38),(7,0,68)]:
    for m in (40,50,60,80,100,150,200,300,500,1000,2000,5000):
        val,out=bounds(a,d,X,m)
        if val<0:
            print(a,d,X,m,float(val),[(float(u),float(v)) for u,v in out]);break
