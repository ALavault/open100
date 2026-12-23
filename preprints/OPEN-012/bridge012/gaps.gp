default(parisize,"512M")
fall(a,k)=prod(j=0,k-1,a-j)
F(r,p,q,n,lo)={my(d=p+r,e=q+r);return(sum(i=0,r,sum(k=0,r,if(lo&&i+k>n,0,binomial(r,i)*binomial(r,k)*fall(n,k)*fall(d-n,r-k)*fall(n,i)*fall(e-n,r-i)*binomial(n-i-k+r-1,r-1)))))}
pos(g)={if(type(g)!="t_POL",if(type(g)!="t_INT"&&type(g)!="t_FRAC",error("bad type"));return(g>=0));for(i=0,poldegree(g),if(!pos(polcoef(g,i)),return(0)));return(1)}
chk(r,p,q,n,lo)={my(e=q+r,g=(n+1)*(e-n+1)*F(r,p,q,n,lo)^2-n*(e-n)*F(r,p,q,n-1,lo)*F(r,p,q,n+1,lo));if(!pos(g)||subst(subst(subst(g,x,0),y,0),z,0)<=0,print("FAIL ",[r,p,q,n]);return(0));return(1)}
go(r)={for(n=1,2*r-1,if(!chk(r,r+y,r+y+z,n,1),return));if(!chk(r,x+r+1+y,x+r+1+y+z,x+2*r,0),return);print([r,2*r])}
for(r=1,14,go(r))
