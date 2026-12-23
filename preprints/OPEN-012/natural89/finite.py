from math import comb as C
def coeffs(m,d,a):
    return [C(m,k)*C(m+d,k)-(C(m-a+1,k+1)*C(m+d+a-1,k-1) if k else 0) for k in range(m+1)]
def lag(m,d,a,X):
    A=B=D=0
    for j,c in enumerate(coeffs(m,d,a)):
        k=m-j
        w=c*(-1)**k*X**k*m**(2*j)
        A+=w;B+=k*w;D+=k*(k-1)*w
    return B*B-A*D
if __name__=='__main__':
 for a,d,X,M in [(6,0,43,60),(6,1,55,60),(7,0,68,60),(5,1,32,300),(4,4,38,1000)]:
    first=None;bad=[]
    for m in range(40,M):
        if lag(m,d,a,X)<0:
            if first is None:first=m
        elif first:bad.append(m)
    print(a,d,first,bad[:10],flush=True)
