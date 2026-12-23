"""Exact verifier. Python 3 standard library only. Run without -O."""
import json
from math import comb
from collections import Counter
if not __debug__:
    raise RuntimeError('Assertions required')
D=10**12
cases={}
with open('points.txt') as fd:
    for line in fd:
        p,q,a,data=line.split(maxsplit=3)
        key=int(p),int(q),int(a)
        assert key not in cases
        cases[key]=json.loads(data)
exception=(44,45,6)
counts=Counter()

def test(p,q,a,c):
    points=cases.pop((p,q,a))
    assert c[0]==1 and min(c)>0
    d=len(c)-1
    assert d==p-(a==0 and p==q)
    # Independent comparison to Alexandersson Prop. 2.1, including a=0.
    assert c+[0]*(p-d)==[comb(p,k)*comb(q,k)-
        (comb(p-a+1,k+1)*comb(q+a-1,k-1) if k else 0) for k in range(p+1)]
    bad=(p,q,a)==exception
    target=d-2*bad
    assert len(points)==max(0,target-1)
    sign=(-1)**d
    last=None
    for z in points:
        assert type(z) is int and z<0 and (last is None or last<z)
        v=c[-1]
        scale=D
        for x in reversed(c[:-1]):
            v=v*z+x*scale
            scale*=D
        assert sign*v<0,(p,q,a,z)
        sign=-sign
        last=z
    assert d==0 or sign<0
    if bad:
        u=v=w=0
        for x in reversed(c):
            w,v,u=-36*w+2*v,-36*v+u,-36*u+x
        assert v*v-u*w<0
        print('Laguerre at -36',v*v-u*w)
        for t in range(90):
            assert sum(x*comb(t+89-i,89) for i,x in enumerate(c))==(
                comb(t+45,45)*comb(t+44,44)-comb(t+38,37)*comb(t+51,52))
    counts[p+q]+=1

# prev[j] stores the two distributions ending in U or D at (i-1,j).
for a in range(45):
    prev={}
    for i in range(90):
        row={}
        for j in range(min(i+a,90-i)+1):
            if i==j==0:
                row[0]=([1],[])
                continue
            U0,D0=prev.get(j,([],[]))
            U1,D1=row.get(j-1,([],[]))
            U=U0+[0]*(max(0,len(D0)+1-len(U0)) if D0 else 0)
            for k,v in enumerate(D0): U[k+1]+=v
            B=[0]*max(len(U1),len(D1))
            for arr in (U1,D1):
                for k,v in enumerate(arr): B[k]+=v
            row[j]=(U,B)
            if a<j<=i:
                c=[0]*max(len(U),len(B))
                for arr in (U,B):
                    for k,v in enumerate(arr): c[k]+=v
                test(j,i,a,c)
        prev=row
assert not cases
assert all(counts[n]==(n//2)*(n//2+1)//2 for n in range(2,91))
print('PASS',sum(counts.values()),'shapes, one exception',exception)
