fall(n,j)=prod(i=0,j-1,n-i)
rise(n,j)=prod(i=0,j-1,n+i)
F(s,k,q,r,h)=sum(j=0,h,fall(s,j)*rise(r-s+1+j,h-j)*binomial(r+j-1,j)*fall(h,j)*rise(k+1+j,h-j))
pos(g)={if(type(g)!="t_POL",return(g>=0));for(i=0,poldegree(g),if(!pos(polcoef(g,i)),return(0)));return(1)}
test(l,h,s,q)={my(k=q-h,r=k+l+1,g=(l+1)*F(s+1,k+1,q,r,h-1)*F(s,k+1,q,r,h-1)-l*F(s+1,k,q,r,h)*F(s,k+2,q,r,h-2));if(!pos(g),error("FAIL ",[l,h,s,q]))}
for(l=2,11,for(h=2,l,for(s=0,h-2,test(l,h,s,h+y));test(l,h,h-1+x,h+x+y);test(l,h,h+x,h+x));print(l))
