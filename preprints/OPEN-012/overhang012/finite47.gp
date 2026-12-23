\\ Run from this directory. All arithmetic is exact.
read("model.gp");

natural47(p,d,a) =
  sum(k=0,p,(binomial(p,k)*binomial(p+d,k)-if(k,binomial(p-a+1,k+1)*binomial(p+d+a-1,k-1),0))*x^k);

left47(m,d,i) =
  if(i<0 || i>m,0,binomial(m,i)*fall(d+m,m-i));

right47(m,d,a,i) =
  if(i<a || i>m,0,binomial(m-a,i-a)*fall(d+m+a,m-i));

shifted47(p,a,d,r) = {
  my(m=a+r);
  sum(i=0,m+1,(-x)^i*fall(p,i)*(
    ((p+1-i)*left47(m,d,i)-left47(m,d,i-1))*fall(p,a-1)
    -((p-i)*right47(m,d,a,i)-right47(m,d,a,i-1))*fall(p+d+a-1,a-1)
  ));
}

verify47() = {
  my(a=4,d=3,r=120,n=a+1+r,Z=shifted47(y,a,d,r));
  if(subst(Z,y,200)!=subst(symbol012(200,d,a,r),x,1+x),
    error("shifted symbol mismatch at p=200")
  );
  for(p=5,199,
    my(N=natural47(p,d,a));
    if(poldegree(N,x)!=p || polsturm(N)!=p,error("natural polynomial at p=",p))
  );
  for(p=200,399,
    my(H=subst(Z,y,p));
    if(poldegree(H,x)!=n || polsturm(H)!=n,error("shifted symbol at p=",p))
  );
  print("PASS a=4 d=3 r=120 direct=195 symbol=200");
}

iferr(verify47(),E,print(E);quit(1));
quit(0);
