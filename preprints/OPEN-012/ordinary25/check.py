import os,sys
from itertools import product
from math import comb as C
from collections import Counter
from functools import cache
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from sturm import sturm_count_real
assert __debug__
def dist(w,o):
    q={(tuple([0]*len(w)),len(w),0):1}
    for _ in range(sum(w)):
        nxt=Counter()
        for (u,last,k),v in q.items():
            for j,m in enumerate(w):
                if u[j]>=m or (j and u[j]-u[j-1]>=m-o[j-1]):continue
                nxt[u[:j]+(u[j]+1,)+u[j+1:],j,k+(j>last)]+=v
        q=nxt
    c=Counter()
    for (_,_,k),v in q.items():c[k]+=v
    return tuple(c[k] for k in range(max(c)+1))
def comp(n):
    if not n: yield ()
    for i in range(1,n+1):
        for r in comp(n-i):yield (i,)+r
@cache
def small(n):
    out={}
    for w in comp(n):
        for o in product(*(range(1,min(i,j)+1) for i,j in zip(w,w[1:]))):
            out[dist(w,o)]=(w,o)
    if n==1:out[(1,)]=((1,),())
    for i in range(1,n//2+1):
        for f in small(i):
            for g in small(n-i):
                out[union(f,i,g,n-i)]=(small(i)[f],small(n-i)[g])
    return out
@cache
def vals(f,n,upto):
    return [sum(c*C(n+m-j,n) for j,c in enumerate(f) if j<=m) for m in range(upto)]
def union(f,n,g,r):
    N=n+r
    z=[x*y for x,y in zip(vals(f,n,N),vals(g,r,N))]
    t=[sum((-1)**j*C(N+1,j)*z[k-j] for j in range(k+1)) for k in range(N)]
    while not t[-1]:t.pop()
    return tuple(t)
def ulc(f):
    d=len(f)-1
    return all(f[k]**2*k*(d-k)>f[k-1]*f[k+1]*(k+1)*(d-k+1) for k in range(1,d))
@cache
def count(n,l):
    if n==0:return 1
    return sum(min(i,l)*count(n-i,i) for i in range(1,n+1))
def root(f):
    d,r,s=sturm_count_real(list(f));assert s,(f,d,r)
    return d-r
exc=[];report={};sizes=Counter()
for file in sys.argv[1:]:
 for line in open(file):
    if not line.startswith('EX'):
        n,t,rep,bad,l,_=line.split()
        assert int(t)==count(int(n),1)
        report[int(n)]=(int(t),int(rep),int(bad))
        continue
    L,R=line.split(':')
    n,height,width,nu,mult,*coords=map(int,L.split()[1:])
    f=tuple(map(int,R.split()))
    z=root(f)
    assert z==2, (n,coords,z)
    assert ulc(f)
    W=(0,)*nu+f
    lam=coords[::2];mu=coords[1::2]
    assert sum(lam)-sum(mu)==n
    sizes[n,height,z]+=1
    exc.append((n,height,coords,W,(0,)*(n-len(W))+f[::-1]))
N=max(report)
assert set(report)==set(range(1,N+1))
assert all(sum(v for (size,_,_),v in sizes.items() if size==n)==report[n][2] for n in report)
assert sum(r[0] for r in report.values())==639933316 and sum(r[1] for r in report.values())==160010636
assert sizes[21,3,2]==4 and sizes[25,4,2]==2
print('connected by (size, height, nonreal zeros)',sorted(sizes.items()))
print('totals',sum(r[0] for r in report.values()),sum(r[1] for r in report.values()),len(exc))
stats=Counter();examples={};trials=0
for n,height,coords,W,V in exc:
    for m in range(1,N-n+1):
        for g in small(m):
            for F in (W,V):
                trials+=1
                U=union(F,n,g,m)
                z=root(U)
                if z:
                    p=U[next(j for j,x in enumerate(U) if x):]
                    assert ulc(p)
                    assert height==2 and m==1 and n>=22 and z==2
                    stats[n+m,n,z]+=1
                    examples.setdefault(n+m,(coords,F==V,small(m)[g],U))
print('remainder polynomials',[(k,len(small(k))) for k in range(1,N-16)])
print('disconnected tests',trials,sorted(stats.items()))
for n,ex in sorted(examples.items()):print(n,ex)
