#include "base.h"
int main(){init();for(int n=3;n<=90;n++)for(int i=1;i<=n/2;i++)for(int j=1;j<=n-2*i;j++){
 int k=n-i-j;
 for(int b=1;b<=min(i,j);b++)for(int c=1;c<=min(j,k);c++){
  if(i==k&&b>c)continue;
  if(n>14 && !(n%4==0 && i==n/3 && j==i && b==i-2 && c==i-2) && !(n==88&&i==1&&j==43&&c==38))continue;
  auto h=poly({i,j,k},{b,c});
  cout<<i<<" "<<j<<" "<<k<<" "<<b<<" "<<c<<" :";for(auto &x:h)cout<<" "<<x;cout<<endl;
 }
}}
