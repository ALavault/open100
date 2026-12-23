default(realprecision,60);
N(p,q,a)=sum(k=0,p,(binomial(p,k)*binomial(q,k)-if(k,binomial(p-a+1,k+1)*binomial(q+a-1,k-1),0))*x^k);
run()={for(n=2,90,for(p=1,n\2,for(a=0,p-1,my(q=n-p,f=N(p,q,a),v=polrootsreal(f));print(p," ",q," ",a," ",vector(max(0,#v-1),i,round(10^12*(v[i]+v[i+1])/2))))))}
run()
