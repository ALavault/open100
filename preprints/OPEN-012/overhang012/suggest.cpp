// Untrusted discovery. Only the exact integer tests in brackets.cpp count.
#include <tuple>
#include <cmath>
#include <vector>
#include <iostream>
#include <algorithm>
#include <sstream>
using namespace std;

struct Jacobi {
  vector<double> A,B,C;
  Jacobi(int n,double a,double b): A(n+1),B(n+1),C(n+1) {
    if(!n) return;
    A[1]=(2+a+b)/2; B[1]=(a-b)/2;
    for(int k=2;k<=n;k++){
      double h=2*k+a+b, den=2*k*(k+a+b)*(h-2);
      A[k]=(h-1)*h*(h-2)/den;
      B[k]=(h-1)*(a*a-b*b)/den;
      C[k]=2*(k-1+a)*(k-1+b)*h/den;
    }
  }
  double operator()(double z) const {
    double u=0,v=1;
    for(size_t i=1;i<A.size();i++){
      double w=(A[i]*z+B[i])*v-C[i]*u;
      u=v;v=w;
    }
    return v;
  }
};

string line(int a,int d,int p){
  Jacobi F(p,0,d),G(p-a-1,2,d+2*a);
  for(int rate: {3,8,32,128,512}){
    int n=rate*(p+d+1),sgn=1;
    vector<long long> w;
    double best=0;
    for(int i=1;i<n;i++){
      double theta=acos(-1.)*i/n,z=cos(theta),x=(1-z)/2;
      double y=F(z)+x*pow(1-x,a)*G(z);
      if(sgn*y<0){sgn=-sgn;best=0;w.push_back(0);}
      if(!w.empty() && sgn*y>best){
        best=sgn*y;
        w.back()=llround(ldexp((1-z)/(1+z),28));
      }
    }
    if(int(w.size())==p){
      ostringstream s;
      s<<a<<" "<<d<<" "<<p;
      w.pop_back();
      for(auto z:w)s<<" "<<z;
      return s.str();
    }
  }
  return "";
}

int main(){
  for(auto [a,d,T]:{tuple{5,1,268},tuple{4,4,964},tuple{3,14,805}}){
    vector<string> rows(T);
    #pragma omp parallel for schedule(dynamic)
    for(int p=a+1;p<T;p++)rows[p]=line(a,d,p);
    for(int p=a+1;p<T;p++){
      if(rows[p].empty()){cerr<<"missing "<<a<<" "<<p<<endl;return 1;}
      cout<<rows[p]<<'\n';
    }
    cout.flush();
  }
}
