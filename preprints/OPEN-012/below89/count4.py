def count(n,mode):
    total=fixed=0
    for i in range(1,n-2):
        for j in range(1,n-i-1):
            for k in range(1,n-i-j):
                l=n-i-j-k
                a,b,c=min(i,j),min(j,k),min(k,l)
                if mode and max(a,b,c)<n//2-5: continue
                total+=a*b*c
                if i==l and j==k:fixed+=a*b
    return (total+fixed)//2
for path,start,end,mode in [('exact4.log',4,40,0),('target4.log',41,88,1)]:
    seq=[count(n,mode) for n in range(start,end+1)]
    print(path,sum(seq),seq[-1],flush=True)
    from pathlib import Path
    assert Path(path).exists()
    if Path(path).exists():
        data=Path(path).read_text().splitlines()
        assert len(data)==len(seq)
        for i,row in enumerate(data):
            assert row==f'{i+start} {seq[i]} 0',row
        print(len(data),len(seq))
