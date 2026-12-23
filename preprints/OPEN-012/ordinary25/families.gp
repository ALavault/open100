W(r,p,q,b)=sum(j=0,p,(binomial(p+r-1,r)*binomial(p,j)*binomial(q+r,j+r)-binomial(p+q-b+r,r)*binomial(p+q-b+1,j)*binomial(b-1+r,j+r))*x^j);
test(r,p,b,M,lo,hi)={my(F=W(r,p,y+M,b),D=poldisc(F,x),bad=0);
if(vecmin(Vec(D)*sign(pollead(D)))<=0,error("discriminant"));
for(k=b,M,my(g=subst(F,y,k-M),defect=poldegree(g)-polsturm(g));
if(poldegree(g)!=min(k,p)||poldegree(gcd(g,deriv(g)))!=0,error("degree or multiple root"));
if(defect!=if(k>=lo&&(hi==0||k<=hi),2,0),error("unexpected count"));
if(defect,bad++));
print([r,p,b,M,lo,hi,poldegree(D,y),bad])}
test(2,10,5,17,13,16)
test(2,11,5,14,12,13)
test(2,7,5,963,963,0)
test(3,8,6,220,220,0)
test(4,9,7,151,151,0)
test(5,11,9,57,57,0)
