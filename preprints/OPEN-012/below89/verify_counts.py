from functools import cache
from pathlib import Path
assert __debug__
@cache
def count(n,last):
    if n==0: return 1
    return sum(min(i,last)*count(n-i,i) for i in range(1,n+1))
def rows(n):
    total=fixed=0
    for i in range(1,n-1):
        for j in range(1,n-i):
            k=n-i-j
            total+=min(i,j)*min(j,k)
            if i==k:fixed+=min(i,j)
    return (total+fixed)//2
r=Path('exact3.log').read_text().splitlines()
assert len(r)==88
for n,line in enumerate(r,3):
    f=line.split()
    assert f[:5]==['n',str(n),'total',str(rows(n)),'bins'] and list(map(int,f[5:7]))==[0,0]
    assert sum(map(int,f[7:]))==rows(n)
print('three rows',[(n,sum(map(rows,range(3,n+1)))) for n in (88,89,90)])
r=(Path('exactall.log').read_text()+Path('exact24.log').read_text()).splitlines()
assert len(r)==24
for n,line in enumerate(r,1):
    m,t,o,b,d=map(int,line.split()[:5])
    assert n==m and t==count(n,1) and b==0 and 1<=o<=t<=4*o and d<=6
print('all rows',sum(count(n,1) for n in range(1,25)),sum(int(l.split()[2]) for l in r))
