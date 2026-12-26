// Independent, ordered incidence-column enumeration. C++17, no repository headers.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <cstdlib>
using namespace std;
using Row=vector<int>;
vector<array<int,6>> edges;
vector<int> sites;
void pairup(Row left, array<int,6> e={}) {
    if(left.empty()){ edges.push_back(e); return; }
    int a=left.back(); left.pop_back();
    for(unsigned i=0;i<left.size();++i) {
        Row b=left;
        e[left.size()/2]=(1<<a)|(1<<left[i]);
        b.erase(b.begin()+i);
        pairup(b,e);
    }
}
bool safe(unsigned m,int s) {
    for(int z:edges[m]) if((z&s)==z) return false;
    return true;
}
void require(bool ok){ if(!ok) abort(); }
long long cases;
void verify(const Row &pool,const Row &quads,int h) {
    ++cases;
    array<Row,3> by;
    for(int m:pool) {
        int j=0;
        for(int q:quads) j+=safe(m,q);
        if(j<3){
            if(4*j+h<10) return;
            by[j].push_back(m);
        }
    }
    // Exact survival frequencies for each site, in separate groups.
    int need[3]={int(10*by[0].size()),int(6*by[1].size()),int(2*by[2].size())};
    bool works[8]={};
    for(int b=1;b<8;b++)for(int j=0;j<3;j++)
        if((b>>j&1)&&need[j]) works[b]=true;
    for(int s:sites){
        int diff[3];
        for(int j=0;j<3;j++){
            int k=0;
            for(int m:by[j]) k+=safe(m,s);
            diff[j]=need[j]-k*h;
        }
        bool any=false;
        for(int b=1;b<8;b++) if(works[b]){
            int d=0;
            for(int j=0;j<3;j++) if(b>>j&1) d+=diff[j];
            if(d<=0) works[b]=false;
            else any=true;
        }
        require(any);
    }
}
struct Check {
    Row sizes,h;
    bool separate;
    vector<long long> count;
    void visit(int i,Row cells,Row pool,Row quads,int used){
        int t=sizes.size();
        if(i>=t){
            verify(pool,quads,h[i-t]);
            count[i-t]++;
            if(i+1==t+int(h.size()))return;
        }
        int k=i<t?sizes[i]:4;
        // Cells are disjoint lists of labels. Split each by a count.
        auto fill=[&](auto &self,int j,int rest,int mask,Row next)->void {
            if(j==int(cells.size())){
                if(rest) return;
                if(i<t){
                    if(separate&&k==2&&(used&mask))return;
                    Row smaller;
                    for(int m:pool)if(!safe(m,mask))smaller.push_back(m);
                    visit(i+1,next,smaller,quads,used|mask);
                }else{
                    Row q=quads;q.push_back(mask);
                    visit(i+1,next,pool,q,used);
                }
                return;
            }
            int a=0,b=cells[j];
            for(int l=0;l<=rest;l++){
                Row block=next;
                if(b)block.push_back(b);
                if(a)block.push_back(a);
                self(self,j+1,rest-l,mask|a,block);
                if(!b)break;
                int bit=b&-b;a+=bit;b-=bit;
            }
        };
        fill(fill,0,k,0,{});
    }
    void run(){
        Row pool;
        for(int i=0;i<int(edges.size());i++)pool.push_back(i);
        count.resize(h.size());
        visit(0,{4095},pool,{},0);
        for(int s:sizes) cout<<(s==2?'P':'T');
        cout<<(separate?" separated":" unrestricted");
        for(long long n:count)cout<<" "<<n;
        cout<<endl;
    }
};
int main(){
    pairup({0,1,2,3,4,5,6,7,8,9,10,11});
    require(edges.size()==10395);
    for(int s=1;s<4096;s++) if(__builtin_popcount(s)==5)sites.push_back(s);
    require(sites.size()==792);
    for(Check x:vector<Check>{
        {{2,2,2},{12,7,2},true},{{3,2,2},{14,9,5},true},
        {{3,3,2},{15,9,5},true},{{3,3,3},{12,7,2},true},
        {{2,2},{17,12,7,2},true},{{3,2},{21,15,9,7},true},
        {{3,2},{17,12,7},false},{{3,3},{23,16,11},false},
        {{2},{26,21,15,9},false},{{3},{33,28,21,15},false}
    })x.run();
    cout<<"All "<<cases<<" ordered cases passed."<<endl;
}
