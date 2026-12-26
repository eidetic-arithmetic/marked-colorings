// See Four-Roles.md. Every leaf is proved by integer flow.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif

namespace {
constexpr int vars = 980;                 // 2 colors, 70 sites, 7 indicators
constexpr int source = 2*vars, sink = source+1, inf = 100000;
int opposite(int u) { return (u+vars) % source; }
int var(int i, int color, int l) { return 7*(i+70*color)+l; }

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

struct Arc { int u, v, cap; };
vector<Arc> arcs;
void imply(int u, int v, int cost = inf) {
    arcs.push_back({u,v,cost});
    arcs.push_back({opposite(v),opposite(u),cost});
}

vector<int> forced;
int n, nodes;
bool split; // two ordered pairs if true, an ordered triple and a center otherwise

int flow(int weight) {
    net.reset();
    for (auto [u,v,c] : arcs) net.add(u,v,c==inf ? inf : weight);
    for (int u : forced) {
        net.add(source,u,inf);
        net.add(opposite(u),sink,inf);
    }
    for (int c : {0,1}) for (int i=0; i<n; ++i)
        for (int l=0; l<4; ++l) {
            int u = var(i,c,l), price = l==3 ? 1 : weight;
            net.add(source,u,price);
            net.add(opposite(u),sink,price);
        }
    return net.flow();
}

void verify() {
    ++nodes;
    int pivot = -1, priority = 0;
    array<int,vars> side{};
    for (int weight : {2,1,16}) {
        if (split && weight!=1) continue;
        int budget = split ? (n==20 ? 26 : 89) : 89*(weight-1)+104;
        int baseline = n*(3*weight+1);
        if (flow(weight) > 2*(baseline+budget)) return;

        // The cut suggests a variable. Both truth values are proved below.
        for (int u=0; u<vars; ++u) {
            if ((u/7)%70>=n) continue;
            int s = (net.dist[u]>=0)-(net.dist[opposite(u)]>=0);
            bool changed = side[u] && side[u]!=s;
            if (s) side[u]=s;
            if (s && !changed) continue;
            constexpr int pref[7] = {4,6,3,5,1,1,1};
            int p = (s ? 20 : 10) + pref[u%7];
            if (p>priority) {
                priority=p;
                pivot=u;
            }
        }
    }
    assert(pivot>=0 && "unresolved branch");
    forced.push_back(pivot);
    verify();
    forced.back()=opposite(pivot);
    verify();
    forced.pop_back();
}

void build(int k) {
    int m = 2*k-2, all = (1<<m)-1;
    vector<int> sites;
    int id[256] = {};
    for (int a=0; a<=all; ++a) if (__builtin_popcount(a)==k-1) {
        id[a]=sites.size();
        sites.push_back(a);
    }
    n=sites.size();
    assert(n<=70);
    for (int i=0; i<n; ++i) {
        int a=sites[i], b=id[all-a];
        for (int c : {0,1}) {
            for (int l=0; l<4; ++l) {
                // Index each group in this color's preferred order.
                int u=var(i,c,l);
                if (split ? l%2!=0 : (l==1 || l==2)) imply(u,u-1);
                if (split) {
                    for (int r=0; r<4; ++r)
                        if (r!=l) imply(u,opposite(var(b,c,r)));
                } else if (l==1 || l==3) {
                    // Another triple index or the center forbids the
                    // first triple index on the opposite side.
                    imply(u,opposite(var(b,c,0)));
                }
                // Positions 4,5,6 count the block price.
                if (l<3) imply(u,var(i,c,l+4));
                else for (int r=4; r<7; ++r) imply(u,var(i,c,r));
            }
        }
        for (int l=0; l<4; ++l) {
            int other = split ? (l^1) : (l==3 ? 3 : 2-l);
            imply(var(i,0,l),opposite(var(i,1,other)));
        }
        for (int t=0; t<m-1; ++t) if (((a>>t)&3)==1) {
            int j=id[a+(1<<t)];
            for (int l=0; l<4; ++l) {
                imply(var(j,0,l),var(i,0,l));
                imply(var(i,1,l),var(j,1,l));
            }
        }
        // Consequences of the shifts when a lies below its complement.
        int balance=0;
        bool below=true;
        for (int t=0; t<m; ++t) {
            balance += (a>>t&1) ? 1 : -1;
            if (balance<0) below=false;
        }
        if (below) for (int l : {1,3}) if (split || l==1) {
            forced.push_back(opposite(var(b,0,l)));
            forced.push_back(opposite(var(i,1,l)));
        }
    }
    for (int e=0; e<=all; ++e) if (__builtin_popcount(e)==k-2) {
        int u=all-e;
        int high=m-1;
        while (!(u>>high&1)) --high;
        int red=id[u^(1<<high)], blue=id[u^(u&-u)];
        for (int l=4; l<7; ++l)
            imply(var(red,0,l),opposite(var(blue,1,l)),1);
    }
}
void run(int k, bool ordered_pairs) {
    arcs.clear();
    forced.clear();
    nodes=0;
    split=ordered_pairs;
    build(k);
    verify();
    cout << "rank " << k << (split ? ", pairs, " : ", leaves, ") << nodes << " nodes" << endl;
}
} // namespace

int main(int argc, char **argv) {
    assert(argc==1 || (argc==2 && string(argv[1])=="4"));
    run(4,true);
    if (argc==2) return 0;
    run(5,false);
    run(5,true);
}
