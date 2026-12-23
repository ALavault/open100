check012() = {
  my(total=0);
  foreach([[4,0,50,50],[4,1,50,50],[4,2,50,50],[4,3,50,50],[5,0,50,50],
           [6,0,60,55],[6,1,44,44],[6,2,45,45],[7,0,60,48]],row,
    my(a=row[1],d=row[2]);
    for(p=a+1,row[3]-1,
      my(N=sum(k=0,p,(binomial(p,k)*binomial(p+d,k)-if(k,binomial(p-a+1,k+1)*binomial(p+d+a-1,k-1),0))*x^k));
      if(poldegree(N)!=p || poldegree(gcd(N,deriv(N)))!=0 || polsturm(N)!=p-2*(p>=row[4]),error([a,d,p]));
      total++
    )
  );
  print("PASS ",total," finite cases")
}
iferr(check012(),E,print(E);quit(1));
