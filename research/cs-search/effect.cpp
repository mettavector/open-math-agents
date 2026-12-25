#include <cstdio>
#include <cstdlib>
using U=__uint128_t;
U one[7],m[14];
int p[]={-2,2,4,-1,-5,-7,1,7,-1,6,3,1,-6,-3,-7,5,-4,-2,5,-6,2};
int e[]={-1,1,1,-2,-2,-2,2,2,-3,3,-4,4,4,-5,5,-6,6,-7,-7,-7,7};
inline U step(U b){
 U z=0;
 #pragma clang loop unroll(full)
 for(int i=0;i<7;i++) z|=((b&m[2*i])>>(1<<i))|((b&m[2*i+1])<<(1<<i));
 return z;
}
int main(int argc,char**argv){
 if(argc!=3 || atoi(argv[1])<0 || atoi(argv[2])>2097152 || atoi(argv[1])>=atoi(argv[2]))return 2;
 for(int x=0;x<128;x++)for(int i=0;i<7;i++)if(x>>i&1)one[i]|=U(1)<<x;
 long long hist[128]={};int peak=-1;
 for(int a=atoi(argv[1]);a<atoi(argv[2]);a++){
 for(auto &x:m)x=0;
 for(int j=0;j<21;j++){
 int f=(a>>j&1)?-e[j]:e[j];int i=abs(f)-1;U c=one[abs(p[j])-1];
 m[2*i+(f>0)]|=((p[j]>0)?c:~c)&(f>0?~one[i]:one[i]);
 }
 int diam=0,src=0,dst=0;
 for(int s=0;s<128;s++){
 U b=U(1)<<s,v=b;int k=0;
 while(true){U t=step(b)&~v;if(!t)break;v|=t;b=t;k++;}
 if(k>diam){diam=k;src=s;dst=(unsigned long long)b?__builtin_ctzll(b):64+__builtin_ctzll(b>>64);}
 }
 hist[diam]++;if(diam>peak||diam>=49){printf("hit %d %d %d %d\n",a,diam,src,dst);fflush(stdout);if(diam>peak)peak=diam;}
 }
 for(int i=0;i<128;i++)if(hist[i])printf("hist %d %lld\n",i,hist[i]);
}
