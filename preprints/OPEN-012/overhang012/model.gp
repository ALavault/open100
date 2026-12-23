\\ Each row gives [left overhang, length difference, shift, tail origin].
cases012 = [[3,0,0,9],[3,1,0,10],[3,2,0,11],[3,3,3,19],[3,4,7,78],[3,5,12,194],[3,6,22,545],[3,7,35,1269],[3,8,55,2930],[4,0,3,32],[4,1,11,167],[4,2,40,1571],[5,0,70,4535]];
fall(z,j) = prod(i=0,j-1,z-i);
mult(p,d,a,r,k) = ((k+1)*fall(p+d+a-k,a)*fall(p,a-1)-k*fall(p+d+a-1,a-1)*fall(p-k,a))*fall(p+d+a+r-k,r);
symbol012(p,d,a,r) = sum(i=0,a+1+r,binomial(p,i)*sum(j=0,i,(-1)^(i-j)*binomial(i,j)*mult(p,d,a,r,j))*x^i);
primitive012(a,d,r) = {my(g=symbol012(y,d,a,r));g/content(g);}
zoom012(G,n) = {my(T=subst(G,x,x+1));sum(i=0,n,polcoef(T,i,x)*y^(n-i)*x^i);}
