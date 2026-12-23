test(j)={my(b=j+x,p=b+1+y,q=p+z,L=p+q-b,H=vector(j+2,i,binomial(q,i-1)-if(i==1,0,binomial(L-1,i-2)*binomial(b+1,i)/binomial(p,i-1))),g=numerator(H[j+1]^2-H[j]*H[j+2]),den=denominator(H[j+1]^2-H[j]*H[j+2]));if(den!=if(j==1,12*p^2*(p-1),144*p^2*(p-1)^2*(p-2)),error("denominator"));print([j,den,subst(subst(subst(g,x,0),y,0),z,0)]);for(i=0,poldegree(g,x),for(k=0,poldegree(g,y),for(l=0,poldegree(g,z),my(v=polcoef(polcoef(polcoef(g,i,x),k,y),l,z));if(v<0,error("negative coefficient")))))}
test(1)
test(2)
