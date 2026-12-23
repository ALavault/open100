from word import W
from math import comb as C
from collections import Counter
def direct(p,q,b):
    # prefix tableau words with last row and number of upward transitions
    states={(0,0,0):1}
    for i in range(p+q):
        nxt=Counter()
        for (u,last,j),count in states.items():
            v=i-u
            if u<q:nxt[u+1,0,j+last]+=count
            if v<p and v<u+p-b:nxt[u,1,j]+=count
        states=nxt
    ans=Counter()
    for (_,_,j),count in states.items():ans[j]+=count
    return [ans[j] for j in range(p+1)]
assert __debug__
n=0
for p in range(1,16):
 for q in range(p,21):
  for b in range(p+1):
    f=direct(p,q,b)
    assert f==[C(p,j)*C(q,j)-(C(p+q-b-1,j-1)*C(b+1,j+1) if j else 0) for j in range(p+1)]
    d=p-int(p==b==q)
    assert all(f[j]**2*j*(d-j)>f[j-1]*f[j+1]*(j+1)*(d-j+1) for j in range(1,d))
    w=W((q,p),(b,))
    assert list(w)==[C(p,j)*C(q,j)-(C(p+q-b+1,j)*C(b-1,j) if b else 0) for j in range(p+1)]
    n+=1
print(n,'two-row checks passed')
