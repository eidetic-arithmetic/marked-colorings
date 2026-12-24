#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
int pc(U a){return __builtin_popcountll(a);}
const U all=(1ULL<<35)-1;
U nb[35],side[21];
int tri[35],pairsMask[21],reps;
U avoids[21];

#define FORE(k,X) for(U k=(X);k;k&=k-1)
int id(U x){return __builtin_ctzll(x);}
struct Profile{U H,C,D;};
vector<vector<Profile>> profiles(22);
void generate(const char* path){
 int p[7]={0,1,2,3,4,5,6},idx[128];
 for(int i=0;i<35;i++)idx[tri[i]]=i;
 for(int i=0;i<21;i++)idx[pairsMask[i]]=i;
 vector<Profile> raw;
 U H,C,D;
 ifstream f(path);
 while(f>>H>>C>>D)raw.push_back({H,C,D});
 set<array<U,3>> uniq;
 do{
    U pm[128]={};
    for(int i=1;i<128;i++)pm[i]=pm[i&(i-1)]|(1<<p[id(i)]);
    for(auto [h,c,d]:raw){
        U a=0,b=0,e=0;
        FORE(k,h)a|=1ULL<<idx[pm[pairsMask[id(k)]]];
        FORE(k,c)b|=1ULL<<idx[pm[tri[id(k)]]];
        FORE(k,d)e|=1ULL<<idx[pm[tri[id(k)]]];
        assert(pc(a)+pc(b)+pc(e)<=21 && pc(b)+pc(e)<=15);
        if(uniq.insert({a,b,e}).second)profiles[pc(a)+pc(b)+pc(e)].push_back({a,b,e});
    }
 }while(next_permutation(p,p+7));
 assert(raw.size()==240 && uniq.size()==379239);
 cerr<<uniq.size()<<endl;
}
int match(U R,U S,U H){
 int m=0;
 for(int i=0;i<21;i++)if(!(H>>i&1)){
    U r=R&side[i],s=S&side[i];
    if(r&&s){R^=r&-r;S^=s&-s;++m;}
 }
 return m;
}
long long survivors=0;
void check(U A,U B,U a,U b){
 int L=2*pc(all^(A|B))+pc(a&b);
 if(L>41)return;
 U R=B|(a&~b),S=A|(b&~a);int M=match(R,S,0);
 assert(L+M>=26);
 for(int j=L+M-26;j<=21;j++)for(auto [H,C,D]:profiles[j]){
    if(D&(A|B))continue;
    int loss=L-pc(C&~(A|B))-pc(D);
    if(loss>26||loss+M>26+pc(H))continue;
    int k=match(R,S,H);
    if(loss+k>26)continue;
    survivors++;
    cout<<A<<" "<<B<<" "<<H<<" "<<C<<" "<<D<<" "<<loss<<" "<<k<<"\n";
 }
}
void gen(U A,U B,U a,U b,U C,int left,int need){
 if(need<=0)check(A,B,a,b);
 if(left==0)return;
 while(C&&pc(C)>=need){
    int i=id(C);U x=C&-C;C-=x;
    gen(A,B|x,a,b|nb[i],C&~nb[i],left-1,need-1);
 }
}
int main(int argc,char** argv){
#ifdef NDEBUG
#error assertions required
#endif
 int t=0;
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++)tri[t++]=(1<<i)|(1<<j)|(1<<k);
 for(int i=0;i<35;i++)for(int j=0;j<35;j++)if(!(tri[i]&tri[j]))nb[i]|=1ULL<<j;
 t=0;
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){
    for(int k=0;k<35;k++)if(tri[k]>>i&tri[k]>>j&1)side[t]|=1ULL<<k;
    pairsMask[t]=(1<<i)|(1<<j);
    for(int k=0;k<35;k++)if(!(pairsMask[t]&tri[k]))avoids[t]|=1ULL<<k;
    t++;
 }
 assert(argc==2);generate(argv[1]);
 U A;
 while(cin>>A){
    ++reps;assert(A<=all);
    U a=0;FORE(k,A)a|=nb[id(k)];
    gen(A,0,a,0,all^A,pc(A),15-pc(A));
 }
 assert(reps==530 && survivors==4922);
 cerr<<survivors<<endl; }