#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
int pc(U a){return __builtin_popcountll(a);}
const U all=(1ULL<<35)-1;
U nb[35],side[21];
int tri[35],reps,flows;
long long tot=0;
#define FORE(k,X) for(U k=(X);k;k&=k-1)
int id(U x){return __builtin_ctzll(x);}
void check(U A,U B,U a,U b){
 int n=pc(A)+pc(B);tot++;
 int lim=n-6-pc(a&b);
 if(lim<0)return;
 // Direct paths consume distinct endpoint triples and pairs.
 U R=B|(a&~b),S=A|(b&~a);
 U initialR=R,initialS=S;
 int initial=lim;
 for(int i=0;i<21;i++){
    U r=R&side[i],s=S&side[i];
    if(r&&s){
        R^=r&-r;S^=s&-s;if(--lim<0)return;
    }
 }
 // Nodes: red requirements 0..34, blue requirements 35..69,
 // pair in/out 70..90 and 91..111, flexible triple in/out
 // 112..146 and 147..181, source 182, sink 183.
 flows++;
 int net[190][190]={};
 for(int i=0;i<21;i++){
    net[70+i][91+i]=1;
    FORE(k,side[i]&initialR)net[id(k)][70+i]=1;
    FORE(k,side[i]&initialS)net[91+i][35+id(k)]=1;
 }
 for(int i=0;i<35;i++)net[182][i]=net[35+i][183]=1;
 FORE(k,a&b){
    int t=id(k);net[112+t][147+t]=1;
    for(int i=0;i<21;i++)if(side[i]>>t&1){
       net[91+i][112+t]=net[147+t][70+i]=1;
    }
 }
 lim=initial;
 // Unit residual augmentations. Stop once the loss budget is exceeded.
 while(1){
    int q[190],p[190]={},len=1;q[0]=182;p[182]=183;
    for(int l=0;l<len&&!p[183];l++){
        int u=q[l];
        for(int j=0;j<184;j++)if(net[u][j]&&!p[j]){p[j]=u+1;q[len++]=j;}
    }
    if(!p[183])break;
    for(int v=183;v!=182;v=p[v]-1){
        int u=p[v]-1;--net[u][v];++net[v][u];
    }
    if(--lim<0)return;
 }
 cerr<<"unresolved "<<A<<" "<<B<<endl;
 exit(1);
}
// B ranges over independent subsets of the disjointness graph outside A.
void gen(U A,U B,U a,U b,U C,int left,int need){
 if(need<=0)check(A,B,a,b);
 if(left==0)return;
 while(C&&pc(C)>=need){
    int i=id(C);U x=C&-C;C-=x;
    gen(A,B|x,a,b|nb[i],C&~nb[i],left-1,need-1);
 }
}
int main(){
 int t=0;
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++)tri[t++]=(1<<i)|(1<<j)|(1<<k);
 for(int i=0;i<35;i++)for(int j=0;j<35;j++)if(!(tri[i]&tri[j]))nb[i]|=1ULL<<j;
 t=0;
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){
    for(int k=0;k<35;k++)if(tri[k]>>i&tri[k]>>j&1)side[t]|=1ULL<<k;
    t++;
 }
 U A;
 while(cin>>A){
    ++reps; if(A>all || pc(A)<6) return 2;
    U a=0;FORE(k,A)a|=nb[id(k)];
    if(a&A) return 2;
    gen(A,0,a,0,all^A,pc(A),12-pc(A));
 }
 cout<<reps<<" representatives, "<<tot<<" pairs, "<<flows<<" flow tests"<<endl;
 return reps!=530 || tot!=74906915;
}
