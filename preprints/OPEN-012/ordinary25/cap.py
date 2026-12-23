from math import comb as C
def cap(r,p,q,b):
 L=p+q-b+1
 return [C(p+r-1,r)*C(p,j)*C(q+r,j+r)-C(L+r-1,r)*C(L,j)*C(b-1+r,j+r) for j in range(min(p,q)+1)]
