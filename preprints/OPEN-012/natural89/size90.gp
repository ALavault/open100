N(p,q,a)=sum(k=0,p,(binomial(p,k)*binomial(q,k)-if(k,binomial(p-a+1,k+1)*binomial(q+a-1,k-1),0))*x^k);
test()={my(ncases=0);for(n=90,90,for(p=1,n\2,for(a=0,p-1,my(q=n-p,f=N(p,q,a));ncases++;if(polsturm(f)<poldegree(f),print([n,p,q,a,polsturm(f)]))));print(n," ",ncases))}
test()
