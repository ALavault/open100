default(parisize,"512M")
fall(a,k)=prod(j=0,k-1,a-j)
pos(g)={if(type(g)!="t_POL",if(type(g)!="t_INT"&&type(g)!="t_FRAC",error("bad type"));return(g>=0));for(i=0,poldegree(g),if(!pos(polcoef(g,i)),return(0)));return(1)}
G(p,q,r,n)={my(d=p+r,e=q+p);return(sum(i=0,p,sum(j=0,p-i,binomial(r,i)*binomial(p,i+j)*binomial(r+j-1,j)*fall(n,i+j)*fall(d-n,p-i-j)*fall(n,i)*fall(e-n,p-i))))}
test(p,q,r,n,e)={my(g=(n+1)*(e-n+1)*G(p,q,r,n)^2-n*(e-n)*G(p,q,r,n-1)*G(p,q,r,n+1));if(!pos(g)||subst(subst(subst(g,x,0),y,0),z,0)<=0,print("FAIL ",[p,q,r,n]);return(0));return(1)}
both(p,s,n)=test(p,s,s+z,n,p+s+z)&&test(p,s+z,s,n,p+s+z)
run(p)={for(n=1,2*p-1,if(!both(p,p+y,n),return));if(!both(p,p+1+x+y,2*p+x),return);print([p,4*p])}
for(p=1,14,run(p))
