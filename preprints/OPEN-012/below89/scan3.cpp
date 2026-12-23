#include "graeffe.h"
int main(int argc,char**argv){
 init();assert(cert(poly({45,44},{38}))<0);
 int start=atoi(argv[1]),end=atoi(argv[2]),stride=atoi(argv[3]);
 for(int n=start;n<=end;n++){
  long long bins[10]={};
  #pragma omp parallel for schedule(dynamic) reduction(+:bins[:10])
  for(int i=1;i<=n/2;i++)for(int j=1;j<=n-2*i;j++){
   int k=n-i-j;
   for(int b=min(i,j);b>=1;b--)for(int c=min(j,k);c>=1;c--){
    if(i==k&&b>c)continue;
    if((b+7*c+13*i+19*j)%stride)continue;
    int r=cert(poly({i,j,k},{b,c}));
    if(r<0){
     #pragma omp critical
     {cout<<"EX "<<i<<" "<<j<<" "<<k<<" "<<b<<" "<<c<<" "<<r<<endl;}
    }
    bins[r+2]++;
   }
  }
  cout<<"n "<<n<<" total "<<accumulate(bins,bins+10,0LL)<<" bins";for(auto x:bins)cout<<" "<<x;cout<<endl;
 }
}
