#include <bits/stdc++.h>
#include <gmpxx.h>
#include <omp.h>
using namespace std;
using Z=mpz_class;
using V=vector<int>;
using P=vector<Z>;
Z C[260][140];
void init(){
 for(int n=0;n<260;n++){C[n][0]=1;for(int i=1;i<=n&&i<140;i++)C[n][i]=C[n-1][i-1]+C[n-1][i];}
}
Z zero;
P poly(V w,V o){
 int l=w.size(), n=accumulate(w.begin(),w.end(),0);
 V a(l),b(l); a[l-1]=w[l-1];int H=0;
 for(int i=l-2;i>=0;i--){b[i]=a[i+1]-o[i];a[i]=b[i]+w[i];}
 for(int i=0;i<l;i++)for(int j=0;j<=i;j++)if(a[i]>b[j])H=max(H,a[i]-b[j]+i-j);
 int d=n-H;
 P h(d+1),f(d+1);
 for(int m=0;m<=d;m++){
  auto e=[&](int i,int j)->const Z&{int t=a[i]-b[j],k=t-i+j;return k<0?zero:C[t+m][k];};
  if(l==3)f[m]=e(0,0)*(e(1,1)*e(2,2)-e(1,2)*e(2,1))-e(0,1)*(e(1,0)*e(2,2)-e(1,2)*e(2,0))+e(0,2)*(e(1,0)*e(2,1)-e(1,1)*e(2,0));
  else {
   P v(1<<l);v[0]=1;
   for(int s=1;s<(1<<l);s++){
    int i=__builtin_popcount(s)-1;
    for(int j=0;j<l;j++)if((s>>j)&1){
     int r=s^(1<<j);
     if(__builtin_popcount(s>>(j+1))&1) mpz_submul(v[s].get_mpz_t(),v[r].get_mpz_t(),e(i,j).get_mpz_t());
     else mpz_addmul(v[s].get_mpz_t(),v[r].get_mpz_t(),e(i,j).get_mpz_t());
    }
   }
   f[m]=v.back();
  }
  for(int j=0;j<=m;j++) ((j&1)?mpz_submul:mpz_addmul)(h[m].get_mpz_t(),f[m-j].get_mpz_t(),C[n+1][j].get_mpz_t());
  assert(h[m]>0);
 }
 return h;
}
bool exact(const P& h,int z){
 Z u=0,v=0,w=0,D=10000,t=1;
 for(int i=h.size()-1;i>=0;i--){w=-z*w+2*v*D;v=-z*v+u*D;u=-z*u+h[i]*t;t*=D;}
 return v*v<u*w;
}
int hit(const P& h){
 int n=h.size()-1;long double a[128];
 for(int i=0;i<=n;i++)a[i]=h[i].get_d();
 for(long double t=2000;t>0.005L;t*=0.966L){
  long double u=a[n],v=0,w=0,mag=u;
  for(int j=n-1;j>=0;j--){w=-t*w+2*v;v=-t*v+u;u=-t*u+a[j];mag=mag*t+a[j];}
  if(v*v<u*w && abs(u)>1e-11L*mag && exact(h,llround(t*10000)))return llround(t*10000);
 }
 return 0;
}
void show(V w,V o,int t){
 #pragma omp critical
 {cout<<accumulate(w.begin(),w.end(),0)<<" ";for(int x:w)cout<<x<<" ";cout<<": ";for(int x:o)cout<<x<<" ";cout<<"@ "<<t<<endl;}
}
int main(int argc,char**argv){
 init();assert(hit(poly({45,44},{38})));
 int n=atoi(argv[1]);long long cnt=0;
 #pragma omp parallel for schedule(dynamic) reduction(+:cnt)
 for(int i=1;i<=n/2;i++)for(int j=1;j<=n-2*i;j++){
  int k=n-i-j;
  for(int b=min(i,j);b>=1;b--)for(int c=min(j,k);c>=1;c--){
   if(i==k&&b>c)continue;
   V w{i,j,k},o{b,c};
   auto h=poly(w,o);cnt++;
   int t=hit(h);if(t)show(w,o,t);
  }
 }
 cerr<<n<<" "<<cnt<<endl;
}
