from itertools import product
from math import comb
from collections import Counter
tests=0
for a,b,c in product(range(5),repeat=3):
 p,q=a+b,b+c
 if p+q>12:continue
 D=Counter()
 for w in product([0,1],repeat=p+q):
  if sum(w)==p and all(2*sum(w[:i])<=a+i for i in range(len(w)+1)):
   D[sum(x>y for x,y in zip(w,w[1:]))]+=1
 d=max(D)
 assert d==(max(0,b-1) if a==c==0 else min(p,q))
 for k in range(p+q+2):
  assert D[k]==comb(p,k)*comb(q,k)-(comb(max(0,p+q-b-1),k-1)*comb(b+1,k+1) if k else 0)
 for k in range(1,d):assert D[k]**2*k*(d-k)>D[k-1]*D[k+1]*(k+1)*(d-k+1)
 tests+=1
print(tests)
