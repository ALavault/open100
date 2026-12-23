from word import dist
from math import comb as C
from itertools import product
def shapes():
 for r in range(1,4):
  for w in product(range(1,5),repeat=r):
   if sum(w)>8:continue
   for o in product(*(range(1,min(i,j)+1) for i,j in zip(w,w[1:]))):
    yield w,o
def norm(f):
 i=next(i for i,v in enumerate(f) if v)
 return i,len(f)-1-i
def strict(f):
 i,d=norm(f)
 return all(f[i+j]**2*j*(d-j)>f[i+j-1]*f[i+j+1]*(j+1)*(d-j+1) for j in range(1,d))
def test(nat):
 count=0
 for (w,o),(u,h) in product(shapes(),repeat=2):
  a,b=sum(w),sum(u)
  if a+b>10:continue
  p=dist(w,o,nat);q=dist(u,h,nat)
  v,d=norm(p);s,e=norm(q)
  if v>s or a-d-v>b-e-s:continue
  f=dist(w+u,o+(0,)+h,nat)
  assert norm(f)==(s,a+e) and strict(f)
  for k in range(s,s+a+e+1):
   assert f[k]==sum(c*t*C(i+b-j,k-j)*C(a-i+j,k-i) for i,c in enumerate(p) for j,t in enumerate(q) if k>=max(i,j))
  count+=1
 print(nat,count)
test(True)
test(False)
