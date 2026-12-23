test(p,b,n)={my(d=b-1,f=sum(j=0,p,binomial(p,j)^2*x^j),w=if(n,f-sum(j=1,b,binomial(2*p-b-1,j-1)*binomial(b+1,j+1)*x^j),(f-sum(j=0,d,binomial(2*p-d,j)*binomial(d,j)*x^j))/x));if(poldegree(gcd(w,deriv(w)))!=0,error("multiple root"));print([p,b,n,poldegree(w),poldegree(w)-polsturm(w)])}
for(i=0,3,p=40*2^i;test(p,p/5+1,0);test(p,4*p/5,1);test(p,7*p/8,1))
