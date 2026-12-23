import os,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from cap import cap
from check_words import descent_counts
from math import comb as C
assert __debug__
tested=0;direct=0
for r in range(1,13):
 for p in range(1,26):
  for q in range(1,26):
   for b in range(1,min(p,q)+1):
    f=cap(r,p,q,b)
    assert (f[0]==0)==(b==p)
    if r<=6 and p<=10 and q<=10:
        L=p+q-b
        z=descent_counts((L,)*(r+1)+(q,),(L-1,)*r+(q-b,0),r+p+q)
        assert z==[0]*r+f+[0]*(p+q-len(f))
        direct+=1
    v=f[int(b==p):]
    d=len(v)-1
    assert min(v)>0 and all(v[i]**2*i*(d-i)>v[i-1]*v[i+1]*(i+1)*(d-i+1) for i in range(1,d))
    tested+=1
print('ULC and valuation checks',tested,'word comparisons',direct)
