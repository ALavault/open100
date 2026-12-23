import os,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from cap import cap
from sturm import sturm_count_real
for r,limit in enumerate([29,32,35,38,41,43,45],3):
    hits=[]
    for n in range(2*r+2,limit+1):
        for p in range(1,n-r):
            q=n-r-p
            for b in range(1,min(p,q)+1):
                if p+q-b<r+2: continue
                D,Z,S=sturm_count_real(cap(r,p,q,b))
                assert S
                if Z<D:
                    assert n==limit
                    hits.append((p,q,b))
    assert hits
    print(r,limit,hits)
