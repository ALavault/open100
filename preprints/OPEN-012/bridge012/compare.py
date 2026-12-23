from math import comb as C
from pathlib import Path
assert __debug__
def parse(x):return list(map(int,x.split()))
cases=0
for row in Path(__file__).with_name('check.txt').read_text().splitlines():
    l,a,b=map(parse,row.split(':'))
    p,q,r=l
    P,Q,R=p-1,q-1,r+1
    W=[0]*R+[C(R+j-1,j)*C(R+P,P-j)*C(R+Q,Q-j) for j in range(min(P,Q)+1)]
    N=[0]*(min(P+Q,P+R,Q+R)+1)
    for j in range(min(P,Q)+1):
        for i in range(min(P-j,R)+1):
            for k in range(min(Q-j,R)+1):
                N[i+j+k]+=C(R+j-1,j)*C(R,i)*C(R,k)*C(P,i+j)*C(Q,k+j)
    assert a==W and b==N,(l,a,b,W,N)
    cases+=1
assert cases==648
print('Direct coefficient comparisons:',2*cases)
