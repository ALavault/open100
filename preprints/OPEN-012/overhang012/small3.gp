\\ Direct natural descent polynomials for 4 <= p <= 49.
small3() = {
  my(total=0);
  for(d=0,13,for(p=4,49,
    my(N=sum(k=0,p,(binomial(p,k)*binomial(p+d,k)-if(k,binomial(p-2,k+1)*binomial(p+d+2,k-1),0))*x^k));
    if(poldegree(N,x)!=p || polsturm(N)!=p, error([d,p]));
    total++
  ));
  print("PASS ",total," small polynomials")
}
iferr(small3(),E,print(E);quit(1));
