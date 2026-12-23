\\ Direct check on N itself at the threshold. No reversal or truncation.
boundary(a,d,p,h) = {
  my(N=sum(k=0,p,(binomial(p,k)*binomial(p+d,k)-if(k,binomial(p-a+1,k+1)*binomial(p+d+a-1,k-1),0))*x^k));
  my(t=-1000*p^2/h,T=subst(deriv(N),x,t)^2-subst(N,x,t)*subst(deriv(deriv(N)),x,t));
  if(T>=0,error("direct Turan test failed"));
  print("PASS direct Turan a=",a," d=",d," p=",p)
}
iferr(boundary(5,1,268,32261);boundary(4,4,964,37873);boundary(3,14,805,103853),E,print(E);quit(1));
