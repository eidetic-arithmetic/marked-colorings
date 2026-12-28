#include <cassert>
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
using namespace std;

int cap[3][120], joint[3][120][120], budget;
struct Row { array<int,3> d; int h,a,b,s; } rows[1000];
int m, low[1000][1000], highp[1000][1000], pref[12];
vector<pair<int,int>> options;
long long ncalls, answers;
int pc(int x){ return __builtin_popcount(x); }

void build(int j, int type){
  vector<int> W;
  if(type==0)W={30,46};
  if(type==1)for(int i=4;i<12;++i) W.push_back(14|(1<<i));
  if(type==2)for(int e=0;e<4096;++e)if((e&7)==6&&pc(e)==4)W.push_back(e);
  if(type==3)W={30,46,78};
  int D[12][12]={};
  for(int e=0;e<4096;++e)if(pc(e)==4){
    bool ok=e&1; for(int w:W)if((w&e)==0)ok=false;
    if(!ok&&find(W.begin(),W.end(),e)==W.end())continue;
    ++budget;
    for(int x=0;x<12;++x)if(e>>x&1)for(int y=0;y<12;++y)if(e>>y&1)++D[x][y];
  }
  for(auto &line:joint[j])fill(line,line+120,0);
  fill(cap[j],cap[j]+120,0);
  for(int x=0;x<12;++x){
    int d=D[x][x];
    if(++cap[j][d]==1)options.emplace_back(j,d);
    for(int y=0;y<12;++y)if(x!=y){
      int &z=joint[j][d][D[y][y]];
      assert(!z || z==D[x][y]);
      z=D[x][y];
    }
  }
}

bool fits(int i){for(int k=0;k<3;++k)if(!cap[k][rows[i].d[k]])return false;return true;}
void visit(int n,const vector<int>&live,int aa,int bb,int ss){
 ++ncalls;
 if(n==12){
  if(!aa&&!bb&&!ss){
   if(!answers) for(int x:pref){
    auto X=rows[x];for(int v:X.d) cout<<v<<' ';
    cout<<"h "<<X.h<<" a "<<X.a<<" b "<<X.b<<" s "<<X.s<<endl;
   }
   ++answers;
  }
  return;
 }
 if(live.empty())return;
 int best=1001,k=-1,v=-1;
 for(auto [j,d]:options)if(cap[j][d]){
  int u=0;for(int i:live)u+=rows[i].d[j]==d;
  if(!u)return;
  if(u<best)best=u,k=j,v=d;
 }
 for(int i:live)if(rows[i].d[k]==v){
   auto X=rows[i];pref[n]=i;
   bool ok=true;
   for(int t=0;t<=n;++t){
    int y=pref[t],L=0,H=(11-n)*rows[y].s;
    for(int u=0;u<=n;++u)if(t!=u){
      int z=pref[u]; L+=low[y][z]; H+=highp[y][z];
    }
    if(L>3*rows[y].s||H<3*rows[y].s){ok=false;break;}
   }
   if(!ok)continue;
   for(int j=0;j<3;++j)--cap[j][X.d[j]];
   vector<int> next;
   for(int y:live){
    auto Y=rows[y];
    if(y<i&&Y.d[k]==v)continue;
    if(low[i][y]>highp[i][y]||Y.a+X.a>aa||Y.b+X.b>bb||Y.s+X.s>ss||!fits(y))continue;
    next.push_back(y);
   }
   visit(n+1,next,aa-X.a,bb-X.b,ss-X.s);
   for(int j=0;j<3;++j)++cap[j][X.d[j]];
 }
}
int main(){
for(int i=0;i<=3;++i)for(int j=i;j<=3;++j)for(int k=j;k<=3;++k){
 budget=-340;options.clear();m=0;ncalls=answers=0;
 build(0,i);build(1,j);build(2,k);
 if(budget<0)continue;
 vector<int> cand;
 for(auto [a,p]:options)if(a==0)for(auto [b,q]:options)if(b==1)for(auto [c,r]:options)if(c==2)
 for(int x=0;x<=10;++x)for(int y=0;x+y<=10;++y)for(int h=0;h<=11;++h){
  int s=p+q+r+16*y+100*x-120*h-60;if(s<0||s>budget)continue;
  assert(m<1000);
  rows[m]={{p,q,r},h,x,y,s};cand.push_back(m++);
 }
 for(int u:cand)for(int v:cand){
   auto X=rows[u],Y=rows[v];
   int x=X.a,y=Y.a,b=X.b,c=Y.b,r=10-x-y;
   int base=4+26*(x+y)+5*(b+c)-36*(X.h+Y.h);
   for(int t=0;t<3;++t)base+=joint[t][X.d[t]][Y.d[t]];
   int L=100,H=-100;
   for(int z=max(0,b-r)+max(0,c-r);z<=min(x,c)+min(y,b);++z)
    for(int p=max(0,b+c-z-r);p<=min({b,c,(b+c-z)/2});++p){
     int f=base+10*z-4*p;
     if(f>=max(0,X.s+Y.s-budget)&&f<=min(X.s,Y.s))L=min(L,f),H=max(H,f);
    }
   low[u][v]=L;highp[u][v]=H;
 }
 visit(0,cand,10,40,4*budget);
 assert(!answers);
 cout<<i<<j<<k<<" types "<<m<<" calls "<<ncalls<<" survivors "<<answers<<endl;
}
}
