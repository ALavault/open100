S(a,b,q,r)=( (a+b)^2-1)*q*r-2*a*(q+a-1)*(b+1)*(r-b)+a*(q+a-1)*r+(b+1)*(r-b)*q
pos(g)={if(type(g)!="t_POL",return(g>=0));for(i=0,poldegree(g),if(!pos(polcoef(g,i)),return(0)));return(1)}
test(a,b,i,q,r)={my(m=(q+a-1)*(b+1)*(i+1)*(q+a)*b,n=(a+1)*(r-b+1)*(q+2-i)*a*(r-b),g=S(a,b,q,r)*(q+1-i)*n+S(a+1,b-1,q,r)*i*m-2*m*n);return(g)}
bad(g,v)={if(type(g)!="t_POL",if(g<0,return(v),return(0)));for(i=0,poldegree(g),my(h=bad(polcoef(g,i),if(i,concat(v,variable(g)),v)));if(h!=0,return(h)));return(0)}
split(g,d)={my(v=bad(g,[]));if(v==0,return(1));if(d<=0||#v<2,error("sector failed ",v));my(a=v[1],b=v[2],p=split(subst(g,a,a+b),d-1));if(!p,return(0));my(q=split(subst(g,b,b+a),d-1));if(!q,return(0));return(p+q)}
cells=0;leaves=0;
run(a,b,i,t,w)={my(q=a+i+t,r=a+b+1+w,g=test(a,b,i,q,r));if(poldegree(g,H)>10,error("degree"));cells++;leaves+=split(sum(k=0,10,polcoef(g,k,H)*h^(10-k)),70)}
interior(l,m,aa,bb)={
 my(a=l+aa*x*H,b=m+bb*y*H,i=z*H,d=t*H,k=w*H);
 if(bb,run(a,b,i+k,d,k),for(j=0,m,run(a,b,k+j,d,k)));
 run(a,b,i,d+k,i+k);
 for(j=1,l,run(a,b,i,d,i+d+j));
 if(aa,run(a+k,b,i,d,i+d+l+k))
}
go(l,m,aa,bb)={my(a=l+aa*x*H,b=m+bb*y*H,i=z*H,k=w*H);print("CASE ",[l,m,aa,bb]);if(bb,run(a,b,i+k,-1,k),for(j=0,m+1,run(a,b,k+j,-1,k)));for(j=1,l-3,run(a,b,i,-1,i+j));if(aa,run(a+k,b,i,-1,i+l-3+k))}
allcases(l,m,aa,bb)={interior(l,m,aa,bb);go(l,m,aa,bb)}
allcases(5,5,1,1)
for(j=1,4,allcases(j,8,0,1);allcases(8,j,1,0))
if(!pos(S(3+x,x+1+y,2+x,5+3*x+y))||!pos(S(3+x+y,y,2+x+y,4+2*x+3*y)),error("adjacent slack"))
print("Large L: ",cells," sectors, ",leaves," leaves")
