\\ Optional discovery only. No floating point input enters the verifier.
default(realprecision,150);
read("model.gp");
suggest(c) = {
  my([a,d,r,b]=c,n=a+1+r,G=primitive012(a,d,r),K=pollead(zoom012(G,n),y));
  my(R=polrootsreal(K));
  if(#R!=n-2,error(c));
  vector(n-3,i,round(10^10*(R[i]+R[i+1])/2))
}
print(apply(suggest,cases012))
