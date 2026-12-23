coeff(m,d,j)=binomial(m,j)*binomial(m+d,j+d)-if(j>=6,binomial(m-5,j-6)*binomial(m+d+5,j+d+6),0);
test(d,X,M)={my(m=x+M,T=vector(3),eps=vector(3),Q,B);
for(r=0,2,T[r+1]=sum(j=r,26,(-1)^j*X^(j-r)*j!/(j-r)!*m^(52-2*j)*coeff(m,d,j))/binomial(m+d,d);
if(denominator(T[r+1])!=1 && poldegree(denominator(T[r+1]))>0,error("not polynomial"));
eps[r+1]=2*d!*X^(27-r)/((27-r)!*(27+d)!);
if(vecmin(Vec(m^52-T[r+1]))<=0 || vecmin(Vec(m^52+T[r+1]))<=0,error("bad bound")));
Q=T[2]^2-T[1]*T[3]+(2*eps[2]+eps[2]^2+eps[1]+eps[3]+eps[1]*eps[3])*m^104;
print([d,poldegree(Q),vecmax(Vec(Q))<0,vecmax(Vec(Q+m^104/10^10))<0])}
test(1,54,44)
test(2,65,45)
