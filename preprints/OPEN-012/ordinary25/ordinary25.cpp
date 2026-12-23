#include "graeffe.h"
#include "shapes.h"
using U=__uint128_t;
U bin[72][72];
struct Calc{
 int n,deg,lam[25],mu[25],idx[8192],used=0;
 U values[8192][25];
 long long total=0,orbits=0,weights=0,fail=0,deep=0;
 Shape s;
 U* det(int mask,int l){
  if(idx[mask]>=0)return values[idx[mask]];
  U* v=values[idx[mask]=used++];
  if(!mask){fill(v,v+deg+1,1);return v;}
  fill(v,v+deg+1,0);
  int i=l-1,sgn=1;
  for(int z=mask;z;sgn=-sgn){
   int j=31-__builtin_clz(z);z^=1<<j;
   int t=lam[i]-mu[j],k=t-i+j;
   if(k<0)break;
   U* p=det(mask^(1<<j),i);
   if(sgn>0)for(int m=0;m<=deg;m++)v[m]+=p[m]*bin[k][m+k];
   else for(int m=0;m<=deg;m++)v[m]-=p[m]*bin[k][m+k];
  }
  return v;
 }
 void check(){
  total++;
  int r=canonical_orbit_size(&s);if(!r)return;
  weights+=r;orbits++;
  int l=s.l; assert(l<=13);
  shape_to_lam_mu(&s,lam,mu);
  deg=n-1; used=0;fill(idx,idx+(1<<l),-1);
  U* v=det((1<<l)-1,l);P h(deg+1);
  for(int m=0;m<=deg;m++){
   U val=0;
   for(int j=0;j<=m;j++)val+=((j&1)?-bin[j][n+1]:bin[j][n+1])*v[m-j];
   h[m]=(uint64_t)(val>>64);h[m]<<=64;h[m]+=(uint64_t)val;
  }
  while(h.size()>1 && h.back()==0)h.pop_back();
  int nu=0;while(nu<(int)h.size()&& !h[nu])nu++;assert(nu<(int)h.size());h.erase(h.begin(),h.begin()+nu);
  int rep=cert(h);
  deep=max(deep,(long long)rep);
  if(rep<0){
   fail++;
   #pragma omp critical
   {cout<<"EX "<<n<<" "<<l<<" "<<lam[0]<<" "<<nu<<" "<<r;for(int j=0;j<l;j++)cout<<" "<<lam[j]<<" "<<mu[j]; cout<<" :";for(auto &a:h)cout<<" "<<a;cout<<endl;}
  }
 }
 void overlaps(int r){
  if(r+1==s.l){check();return;}
  for(int k=1;k<=min(s.w[r],s.w[r+1]);k++){s.o[r]=k;overlaps(r+1);}
 }
 void comp(int mask){
  s.l=0;int last=0;
  while(mask){
   int i=__builtin_ctz(mask)+1;
   s.w[s.l++]=i-last;last=i;mask&=mask-1;
  }
  s.w[s.l++]=n-last;
  overlaps(0);
 }
};
int main(int argc,char**argv){
 for(int i=0;i<72;i++){bin[0][i]=1;for(int j=1;j<=i;j++)bin[j][i]=bin[j][i-1]+bin[j-1][i-1];}
 for(int n=atoi(argv[1]);n<=atoi(argv[2]);n++){
  assert(n>=1&&n<=25);double start=omp_get_wtime();
  long long t=0,o=0,w=0,f=0,d=0;
  #pragma omp parallel reduction(+:t,o,w,f) reduction(max:d)
  {
   auto holder=make_unique<Calc>(); Calc& z=*holder;z.n=n;
   #pragma omp for schedule(dynamic,64)
   for(int i=0;i<(1<<(n-1));i++)z.comp(i);
   t+=z.total;o+=z.orbits;w+=z.weights;f+=z.fail;d=max(d,z.deep);
  }
  assert(t==w);
  cout<<n<<" "<<t<<" "<<o<<" "<<f<<" "<<d<<" "<<omp_get_wtime()-start<<endl;
 }
}
