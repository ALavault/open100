#define main sweep_entry
#include "all24.cpp"
#undef main
// Distribute prefixes among reachable row-count vectors, storing counts by last row.
using Counts=vector<vector<unsigned long>>;
vector<unsigned long> words(const Shape &s){
 int l=s.l,n=accumulate(s.w,s.w+l,0);
 map<V,Counts> cur;
 auto empty=[&](){return Counts(l,vector<unsigned long>(n+1));};
 cur[V(l)]=empty();cur[V(l)][0][0]=1;
 for(int k=0;k<n;k++){
  map<V,Counts> next;
  for(auto &[v,cc]:cur)for(int j=0;j<l;j++){
   if(v[j]>=s.w[j] || (j && v[j]>=v[j-1]+s.w[j]-s.o[j-1])) continue;
   V vv=v;vv[j]++;
   auto &dest=next[vv];if(dest.empty())dest=empty();
   for(int r=0;r<l;r++)for(int d=0;d<=k;d++)dest[j][d+(r>j)]+=cc[r][d];
  }
  cur.swap(next);
 }
 assert(cur.size()==1);
 vector<unsigned long> ans(n+1);for(auto &row:cur.begin()->second)for(int k=0;k<=n;k++)ans[k]+=row[k];
 return ans;
}
int main(){
 init();
 for(int i=0;i<72;i++){bin[0][i]=1;for(int j=1;j<=i;j++)bin[j][i]=bin[j][i-1]+bin[j-1][i-1];}
 mt19937 gen(20261223);
 Calc z; int small=0,big=0;
 for(int n=1;n<=24;n++){
  z.n=n;
  auto go=[&](){
   if(!canonical_orbit_size(&z.s))return;
   auto &s=z.s;int l=s.l;assert(l<=12);
   z.check();U* f=z.values[z.idx[(1<<l)-1]];
   P h=poly(V(s.w,s.w+l),V(s.o,s.o+l-1));
   assert(h.size()==size_t(z.deg+1));
   vector<unsigned long> ans;
   if(n<=11){ans=words(s);small++;}else big++;
   for(int m=0;m<=z.deg;m++){
    U v=0;for(int j=0;j<=m;j++)v+=((j&1)?-bin[j][n+1]:bin[j][n+1])*f[m-j];
    Z vv=(uint64_t)(v>>64);vv<<=64;vv+=(uint64_t)v;assert(h[m]==vv);
    if(n<=11)assert(ans[m]==v);
   }
   if(n<=11)for(int m=z.deg+1;m<=n;m++)assert(ans[m]==0);
  };
  if(n<=11){
   function<void(int)> rec=[&](int r){if(r+1==z.s.l){go();return;}
    for(int k=1;k<=min(z.s.w[r],z.s.w[r+1]);k++){z.s.o[r]=k;rec(r+1);}};
   for(int i=0;i<(1<<(n-1));i++){
    z.s.l=1;z.s.w[0]=1;
    for(int j=0;j<n-1;j++)if(i>>j&1)z.s.w[z.s.l++]=1;else z.s.w[z.s.l-1]++;
    rec(0);
   }
  }else for(int r=0;r<500;r++){
   auto &s=z.s;s.l=1;s.w[0]=1;
   for(int j=0;j<n-1;j++)if(gen()%2)s.w[s.l++]=1;else s.w[s.l-1]++;
   for(int j=0;j+1<s.l;j++)s.o[j]=1+gen()%min(s.w[j],s.w[j+1]);
   go();
  }
 }
 cout<<"Direct word comparisons "<<small<<"; larger GMP comparisons "<<big<<endl;
}
