N(p,q,a)=sum(k=0,p,(binomial(p,k)*binomial(q,k)-if(k,binomial(p-a+1,k+1)*binomial(q+a-1,k-1),0))*x^k);
for(n=89,110,for(d=n%2,14,if((n-d)%2==0,my(m=(n-d)/2);for(a=4,10,my(f=N(m,m+d,a));if(polsturm(f)<m,print([n,m,d,a]))))))
