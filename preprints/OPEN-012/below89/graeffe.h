#include "base.h"
// The roots of the transform are minus the squares of the old roots.
int cert(P h,int lim=6){
 const int d=(int)h.size()-1;
 P g(d+1);Z t,acc;
 for(int r=0;;r++){
  for(int j=0;j<=d;j++) if(h[j]<=0)return -1;
  bool done=true;
  for(int j=1;j<d;j++){
   t=h[j]*h[j];acc=h[j-1]*h[j+1];acc<<=2;
   if(t<=acc){done=false;break;}
  }
  if(done)return r;
  if(r>=lim)return -2;
  for(int j=0;j<=d;j++){
   acc=0;
   for(int k=1;k<=min(j,d-j);k++) ((k&1)?mpz_submul:mpz_addmul)(acc.get_mpz_t(),h[j-k].get_mpz_t(),h[j+k].get_mpz_t());
   g[j]=h[j]*h[j]+2*acc;
  }
  h.swap(g);
 }
}
