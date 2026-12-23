\\ Run from this directory. All arithmetic here is exact.
read("model.gp");
points012=read("points.txt");
positive012(P,b) = {
  if(vecmin(Vec(subst(P,y,y+b)))<=0,error("nonpositive shifted coefficient"));
}
natural012(p,d,a) = sum(k=0,p,(binomial(p,k)*binomial(p+d,k)-if(k,binomial(p-a+1,k+1)*binomial(p+d+a-1,k-1),0))*x^k);
verify012(j) = {
  my([a,d,r,b]=cases012[j],n=a+1+r,V=points012[j],G=primitive012(a,d,r));
  my(J=zoom012(G,n),w=-2/(2*a-2+d),last=0);
  if(#V!=n-3 || b<n || poldegree(G,x)!=n,error("bad parameters"));
  positive012((-1)^n*pollead(G,x),b);
  positive012(-subst(G,x,w),b);
  positive012(subst(G,x,0),b);
  positive012(subst(G,x,1),b);
  for(i=1,#V,
    if(type(V[i])!="t_INT" || V[i]<=last,error("bad grid"));
    last=V[i];
    positive012((-1)^i*subst(J,x,V[i]/10^10),b)
  );
  for(p=a+1,n-1,
    my(N=natural012(p,d,a));
    if(poldegree(N,x)!=p || polsturm(N)!=p,error("direct ",[j,p]))
  );
  for(p=n,b-1,
    my(H=subst(G,y,p));
    if(poldegree(H,x)!=n || polsturm(H)!=n,error("symbol ",[j,p]))
  );
  print("PASS ",[a,d,r,b]," direct=",n-a-1," symbol=",b-n," tail=",n," roots")
}
all012()={
  if(#points012!=#cases012,error("missing witnesses"));
  for(j=1,#cases012,verify012(j));
  print("PASS all ",#cases012," infinite families")
}
all012()
