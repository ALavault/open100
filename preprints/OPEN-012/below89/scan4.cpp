#include "graeffe.h"
int main(int argc,char**argv){
 init();
 int low=atoi(argv[1]),high=atoi(argv[2]),mode=atoi(argv[3]);
 for(int n=low;n<=high;n++){
  long long t=0,bad=0;
  #pragma omp parallel for reduction(+:t,bad) schedule(dynamic)
  for(int i=1;i<=n/2;i++)for(int j=1;j<=n-2*i-1;j++)
  for(int k=1;k<=n-2*i-j;k++){
   int l=n-i-j-k;
   if(i==l&&j>k)continue;
   if(mode==1&&!(min(i,j)>=n/2-5||min(j,k)>=n/2-5||min(k,l)>=n/2-5))continue;
   for(int a=min(i,j);a>0;a--)for(int b=min(j,k);b>0;b--)for(int c=min(k,l);c>0;c--){
    if(i==l&&j==k&&a>c)continue;
    int r=cert(poly({i,j,k,l},{a,b,c}));t++;
    if(r<0){
     bad++;
     #pragma omp critical
     {cout<<"EX "<<i<<" "<<j<<" "<<k<<" "<<l<<" "<<a<<" "<<b<<" "<<c<<" "<<r<<endl;}
    }
   }
  }
  cout<<n<<" "<<t<<" "<<bad<<endl;
 }
}
