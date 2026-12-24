// Heuristic only. Compile with g++ -std=c++17 -O3 seek27.cpp -o seek27
#include <algorithm>
#include <cassert>
#include <cmath>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;

mt19937 rng(42);

void partitions(int w,int cap,vector<int> part,vector<vector<int>>& out) {
    if (!w) out.push_back(part);
    for (int i=1;i<=min(w,cap);++i) {
        part.push_back(i);
        partitions(w-i,i,part,out);
        part.pop_back();
    }
}

int main(int argc,char**) {
    bool wide=argc>1, warm=argc>2;
    int limit[]={2,4,5,5,4,3,3,2,1,1};
    for (int rep=0; rep<(wide?1:8); ++rep)
    for (int n=9; n<=(wide?18:14); ++n)
    for (int w=0; w<=(wide?limit[n-9]:2); ++w) {
        vector<vector<int>> profiles;
        if (wide) partitions(w,w,{},profiles);
        else profiles.push_back(vector<int>(w,1));
        for (auto marks:profiles) {
        int b=n-7+w;
        marks.resize(n);
        vector<int> a,d;
        for (int x=0; x<(1<<n); ++x) if (__builtin_popcount(x)==4) {
            a.push_back(x);
            int need=1;
            for (int t=0;t<n;++t) if (x>>t&1) need+=marks[t];
            d.push_back(need);
        }
        int N=a.size(), best=9999;
        vector<vector<int>> adj(N);
        for (int i=0;i<N;i++) for (int j=0;j<N;j++)
            if (!(a[i]&a[j])) adj[i].push_back(j);
        vector<int> c(N),pal(N),saved;
        vector<vector<int>> h(b,vector<int>(N));
        int cost=accumulate(d.begin(),d.end(),0);
        auto toggle=[&](int i,int k,int delta) {
            if (delta>0) cost-=c[i]<d[i];
            else cost+=c[i]<=d[i];
            c[i]+=delta;
            pal[i]^=1<<k;
            for (int j:adj[i]) h[k][j]+=delta;
        };
        if (warm) {
            for (int i=0;i<N;i++) {
                int x=a[i];
                for (int t=0;t<(n==9?2:3);++t)
                    if (__builtin_popcount(x&(7<<(3*t)))>=2) toggle(i,t,1);
                for (int t=10;t<n;t++) if (x>>t&1) toggle(i,t-7,1);
                int k=n-7;
                for (int t=0;t<n;t++) for (int j=0;j<marks[t];++j,++k)
                    if (x>>t&1) toggle(i,k,1);
                assert(k==b);
            }
            assert(cost==(n==9?33:27));
            saved=pal;
            best=cost;
        }
        for (int step=0;step<(wide?60000:300000);step++) {
            int i=rng()%N;
            for (int z=0;z<30 && c[i]>=d[i];z++) i=rng()%N;
            int k=rng()%b;
            if (pal[i]>>k&1) continue;
            double temp=0.12+2.6*pow(1.-(step%30000)/30000.,2);
            double budget=(c[i]<d[i])-temp*log((1.+rng())/4294967297.);
            if (h[k][i]>budget+6) continue;
            vector<int> rem;
            for (int j:adj[i]) if (pal[j]>>k&1) {
                rem.push_back(j);
                if (c[j]<=d[j]) budget--;
                if (budget<0) break;
            }
            if (budget<0) continue;
            for (int j:rem) toggle(j,k,-1);
            toggle(i,k,1);
            for (int j:rem) for (int l=0;l<b && c[j]<d[j];l++)
                if (!h[l][j] && !(pal[j]>>l&1)) toggle(j,l,1);
            if (cost<best) {
                best=cost;
                saved=pal;
                if (best<27) break;
            }
        }
        // Recount the best state from its masks, independent of incremental costs.
        int total=0;
        vector<int> histogram(w+2);
        for (int i=0;i<N;i++) {
            assert(saved[i]<(1<<b));
            for (int j=0;j<i;j++) if (!(a[i]&a[j])) assert(!(saved[i]&saved[j]));
            int loss=max(0,d[i]-__builtin_popcount(saved[i]));
            total+=loss;
            histogram[loss]++;
        }
        assert(total==best);
        cerr<<n<<" "<<w<<" "<<best<<"\n";
        if (best<27) {
            cout<<n<<" "<<w<<" "<<best<<"\n";
            for (int e:marks) cout<<e<<" ";
            cout<<"\n";
            for (int count:histogram) cout<<count<<" ";
            cout<<"\n";
            for (int j=0;j<N;j++) cout<<a[j]<<" "<<saved[j]<<"\n";
            return 0;
        }
    }
}
}
