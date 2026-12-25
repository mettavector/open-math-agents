#include <algorithm>
#include <cmath>
#include <cstdio>
#include <random>
#include <cstdlib>
using namespace std;
const int M=(1<<18)-1;
unsigned C[22];
int n;
int miss(unsigned a,unsigned b,unsigned c){
 unsigned x=a&b,y=a&~b,z=b&~a,w=M&~(a|b);
 return !(x&c)+!(y&c)+!(z&c)+!(w&c)+!(x&~c)+!(y&~c)+!(z&~c)+!(w&~c);
}
int score(int i,unsigned x,int &d){
 int v=0;d=0;
 for(int j=0;j<n;j++)if(j!=i){
  int b=9-__builtin_popcount(x^C[j]);d+=(b*b-1)/8;
  for(int k=0;k<j;k++)if(k!=i)v+=miss(x,C[j],C[k]);
 }
 return v;
}
int main(int argc,char**argv){
 if(argc!=5 || (atoi(argv[1])!=20 && atoi(argv[1])!=21))return 2;
 n=atoi(argv[1]);int target=atoi(argv[2]);mt19937 r(atoi(argv[3]));
 int best=10000;
 for(int run=0;run<atoi(argv[4]);run++){
  for(int i=0;i<n;i++){C[i]=0;while(__builtin_popcount(C[i])<9)C[i]|=1u<<(r()%18);}
  int m=0,d=0;
  for(int i=0;i<n;i++){int b;m+=score(i,C[i],b);d+=b;}m/=3;d/=2;
  for(int t=0;t<200000;t++){
   int i=r()%n,a,b;
   do a=r()%18;while(!(C[i]>>a&1));
   do b=r()%18;while(C[i]>>b&1);
   unsigned x=C[i]^(1u<<a)^(1u<<b);
   int da,db;int delta=score(i,x,da)-score(i,C[i],db);
   int nd=d+da-db;
   double diff=delta+0.46*(abs(nd-target)-abs(d-target));
   double T=1.6*exp(-3.2*t/200000.);
   if(diff<=0||r()/4294967296.<exp(-diff/T)){
    C[i]=x;m+=delta;d=nd;
    if((d>=target&&m<best)||!m){
     best=m;printf("%d %d %d %d",m,d,run,t);for(int j=0;j<n;j++)printf(" %u",C[j]);puts("");fflush(stdout);
     if(!m)return 0;
    }
   }
  }
 }
}
