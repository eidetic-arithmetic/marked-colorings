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
vector<pair<U,U>> profiles;
long long tested=0;
void generate(){
    for(U H=0;H<(1ULL<<21);++H){
        if(pc(H)<4)continue;
        U covers=all;
        FORE(k,H)covers&=~avoids[id(k)];
        if(pc(covers)<8)continue;
        int common=127;
        U closure=0;
        for(int i=0;i<21;i++){
            if(H>>i&1)common&=pairsMask[i];
            if(!(avoids[i]&covers))closure|=1ULL<<i;
        }
        if(!common && H==closure){
            assert(pc(covers)<=10);
            profiles.emplace_back(H,covers);
        }
    }
    assert(profiles.size()==3150);
}
void check(U A,U B,U a,U b){
    int L=2*pc(all^(A|B))+pc(a&b);
    if(L>36)return;
    for(auto [H,C]:profiles){
        int budget=26-L+pc(C&~(A|B));
        if(budget<0)continue;
        tested++;
        U R=B|(a&~b),S=A|(b&~a);
        for(int i=0;i<21;i++)if(!(H>>i&1)){
            U r=R&side[i],s=S&side[i];
            if(r&&s){
                R^=r&-r;
                S^=s&-s;
                if(--budget<0)break;
            }
        }
        assert(budget<0);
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
int main(){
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
 generate();
 U A;
 while(cin>>A){
    ++reps;assert(A<=all);
    U a=0;FORE(k,A)a|=nb[id(k)];
    gen(A,0,a,0,all^A,pc(A),17-pc(A));
 }
 cout<<reps<<" orbits, "<<profiles.size()<<" profiles, "<<tested<<" joint tests"<<endl;
 assert(reps==530 && tested==11309269);
}
