#include "base.h"
int main(){
 init();int n=88;
 int dist[100]={}; double m1=0,m2=0;
 for(int t=0;t<5000;t++){
  int i=1+rand()%(n-2),j=1+rand()%(n-i-1),k=n-i-j;
  V w{i,j,k},o{1+rand()%min(i,j),1+rand()%min(j,k)};
  auto h=poly(w,o);int d=h.size()-1;
  double a[100];for(int j=0;j<=d;j++)a[j]=h[j].get_d();
  int bad=0;
  for(int j=1;j<d;j++){
   double x=sqrt(a[j-1]/a[j+1]),u=0,m=0;
   for(int k=d;k>=0;k--){u=-x*u+a[k];m=m*x+a[k];}
   if((j%2?-1:1)*u<1e-10*m)bad++;
   m1+=abs(u)/m<1e-10;m2++;
  }
  dist[bad]++;
 }
 for(int j=0;j<90;j++)if(dist[j])cout<<j<<":"<<dist[j]<<" ";cout<<m1/m2<<endl;
}
