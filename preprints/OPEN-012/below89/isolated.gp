f=sum(k=0,44,(binomial(44,k)*binomial(45,k)-if(k,binomial(39,k+1)*binomial(50,k-1),0))*x^k);
g=(1+89*x)*f+x*(1-x)*deriv(f);
print([poldegree(f),polsturm(f),poldegree(g),polsturm(g)])
