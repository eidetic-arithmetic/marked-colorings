// See Four-Point-Test.md. Dinic network adapted from four-roles.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif

namespace {
constexpr int vars = 560;                 // 2 colors, 70 sites, 4 positions
constexpr int source = 2*vars, sink = source+1, inf = 100000;
int opposite(int u) { return (u+vars) % source; }
int var(int i, int color, int l) { return 4*(i+70*color)+l; }

struct Network {
    struct Edge { int to, next, cap; };
    int head[sink+1], ptr[sink+1], dist[sink+1], edges;
    Edge a[50000];

    void reset() {
        edges = 0;
        fill(head, head+sink+1, -1);
    }
    void add(int u, int v, int cap) {
        assert(edges+2 <= int(size(a)));
        a[edges] = {v,head[u],cap};
        head[u] = edges++;
        a[edges] = {u,head[v],0};
        head[v] = edges++;
    }
    bool levels() {
        fill(dist, dist+sink+1, -1);
        int queue[sink+1], end = 0;
        queue[end++] = source;
        dist[source] = 0;
        for (int i=0; i<end; ++i) {
            int u = queue[i];
            ptr[u] = head[u];
            for (int j=head[u]; j>=0; j=a[j].next) {
                int v = a[j].to;
                if (a[j].cap && dist[v] == -1) {
                    dist[v] = dist[u]+1;
                    queue[end++] = v;
                }
            }
        }
        return dist[sink] != -1;
    }
    int augment(int u, int bound) {
        if (u==sink) return bound;
        int sent = 0;
        for (int& j=ptr[u]; j>=0; j=a[j].next) {
            int v = a[j].to;
            if (a[j].cap && dist[v]==dist[u]+1) {
                int delta = augment(v,min(bound-sent,a[j].cap));
                a[j].cap -= delta;
                a[j^1].cap += delta;
                sent += delta;
                if (sent==bound) break;
            }
        }
        return sent;
    }
    int flow() {
        int total = 0;
        while (levels()) total += augment(source,inf);
        return total;
    }
} net;

enum Price { hard, block, three };
struct Arc { int u, v; Price price; };
vector<Arc> arcs;
void imply(int u, int v, Price price=hard) {
    arcs.push_back({u,v,price});
    arcs.push_back({opposite(v),opposite(u),price});
}

vector<int> forced;
int nodes;
void build() {
    vector<int> sites;
    int id[256] = {};
    for (int a=0; a<256; ++a) if (__builtin_popcount(a)==4) {
        id[a]=sites.size();
        sites.push_back(a);
    }
    assert(sites.size()==70);
    for (int i=0; i<70; ++i) {
        int a=sites[i], b=id[255-a];
        for (int c : {0,1}) {
            for (int l=0; l<4; ++l) {
                int u=var(i,c,l);
                if (l) imply(u,u-1);
                for (int r=0; r<4; ++r)
                    if (r!=l) imply(u,opposite(var(b,c,r)));
            }
        }
        for (int l=0; l<4; ++l)
            imply(var(i,0,l),opposite(var(i,1,3-l)));
        for (int t=0; t<7; ++t) if (((a>>t)&3)==1) {
            int j=id[a+(1<<t)];
            for (int l=0; l<4; ++l) {
                imply(var(j,0,l),var(i,0,l));
                imply(var(i,1,l),var(j,1,l));
            }
        }
        // If a lies below its complement, red cannot use two indices
        // at the complement. Reverse the roles for blue.
        int balance=0;
        bool below=true;
        for (int t=0; t<8; ++t) {
            balance += (a>>t&1) ? 1 : -1;
            if (balance<0) below=false;
        }
        if (below) {
            forced.push_back(opposite(var(b,0,1)));
            forced.push_back(opposite(var(i,1,1)));
        }
        for (int l=0; l<3; ++l)
            imply(opposite(var(i,0,l)),var(i,1,2-l),three);
    }
    for (int e=0; e<256; ++e) if (__builtin_popcount(e)==3) {
        int u=255-e, high=7;
        while (!(u>>high&1)) --high;
        int red=id[u^(1<<high)], blue=id[u^(u&-u)];
        for (int l=0; l<3; ++l)
            imply(var(red,0,l),opposite(var(blue,1,l)),block);
    }
}

int flow(int weight) {
    net.reset();
    const int capacity[]={inf,weight,weight-1};
    for (auto [u,v,price] : arcs) net.add(u,v,capacity[price]);
    for (int u : forced) {
        net.add(source,u,inf);
        net.add(opposite(u),sink,inf);
    }
    for (int u=0; u<vars; ++u) {
        net.add(source,u,1);
        net.add(opposite(u),sink,1);
    }
    return net.flow();
}

constexpr int allowance=26;
void verify() {
    ++nodes;
    int pivot=-1, priority=0;
    array<int,vars> side{};
    for (int weight : {4,1,27,11}) {
        if (flow(weight)>2*(280+89*weight+allowance)) return;
        // The cut only suggests a variable. Check both truth values.
        for (int u=0; u<vars; ++u) {
            int s=(net.dist[u]>=0)-(net.dist[opposite(u)]>=0);
            bool changed=side[u] && side[u]!=s;
            if (s) side[u]=s;
            if (s && !changed) continue;
            constexpr int pref[]={4,6,3,5};
            int p=(s ? 20 : 10)+pref[u%4];
            if (p>priority) {
                priority=p;
                pivot=u;
            }
        }
    }
    assert(pivot>=0);
    forced.push_back(pivot);
    verify();
    forced.back()=opposite(pivot);
    verify();
    forced.pop_back();
}
void check_boundary() {
    const char r[]="4444444444220004444422000222000000044444220002220000000222000000000000";
    const char s[]="0000000000001110000000111111111444400000111111114444444111444444444444";
    int count[2][256]={};
    int j=0, f3=0, f4=0, b=0;
    for (int a=0; a<256; ++a) if (__builtin_popcount(a)==4) {
        int x=count[0][a]=r[j]-'0', y=count[1][a]=s[j]-'0';
        assert(x>=0 && y>=0 && x+y<=4);
        f3+=max(0,3-x-y);
        f4+=4-x-y;
        ++j;
    }
    assert(j==70 && r[j]==0 && s[j]==0);
    for (int a=0; a<256; ++a) if (__builtin_popcount(a)==4) {
        for (auto& row : count)
            if (row[a] && row[255-a]) assert(row[a]==1 && row[255-a]==1);
        for (int t=0; t<7; ++t) if (((a>>t)&3)==1) {
            assert(count[0][a]>=count[0][a+(1<<t)]);
            assert(count[1][a]<=count[1][a+(1<<t)]);
        }
    }
    for (int e=0; e<256; ++e) if (__builtin_popcount(e)==3) {
        int price=3;
        for (auto& row : count) {
            int high=0;
            for (int a=0; a<256; ++a) if (!(a&e)) high=max(high,row[a]);
            price=min(price,high);
        }
        b+=price;
    }
    assert(f3==28 && f4==55 && b==61);
    assert(f3+b==89 && f4+b==89+allowance+1);
}
} // namespace

int main() {
    check_boundary();
    build();
    verify();
    cout << "allowance " << allowance << ", nodes " << nodes << endl;
}
