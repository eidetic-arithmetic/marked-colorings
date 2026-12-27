// Pair test for Isolated-Terminals.md. Only the forced sites at the two
// active misses and counting on six-set extensions are used.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <vector>

using namespace std;
using Triple = array<int,3>;
using Sites = bitset<792>;
constexpr int top = 4095;
constexpr Triple sizes[] = {{4,2,1},{3,3,1},{3,2,2}};
constexpr int excess[] = {6874,10114,15514};
constexpr int single[] = {1800,1356,0};

vector<int> bits[4096], sites;
int id[4096];
Sites disjoint[4096];
vector<Triple> parts[4096][3], assignments[4096];

int weight(int v) { return __builtin_popcount(unsigned(v)); }

vector<Triple> split(int m, Triple sizes) {
    vector<Triple> out;
    for (int a=m;; a=(a-1)&m) {
        if (weight(a)==sizes[0]) {
            int r=m^a;
            for (int b=r;; b=(b-1)&r) {
                if (weight(b)==sizes[1]) out.push_back({a,b,r^b});
                if (!b) break;
            }
        }
        if (!a) break;
    }
    return out;
}

void setup() {
    for (int v=1; v<=top; v++) {
        for (int x=1; x<=v; x*=2) if (x&v) bits[v].push_back(x);
        if (weight(v)!=5) continue;
        id[v]=int(sites.size());
        sites.push_back(v);
        for (int i=0; i<3; i++) parts[v][i]=split(top^v,sizes[i]);
        for (int a=0; a<=4; a++) for (int b=0; b<=4; b++) {
            int c=5-a-b;
            if (c<0 || c>4) continue;
            for (auto p:split(v,{a,b,c})) assignments[v].push_back(p);
        }
    }
    assert(sites.size()==792);
    for (int v:sites) for (int w:sites) if (!(v&w)) disjoint[v].set(id[w]);
}

struct Root {
    int c;
    Triple p,u;
    Sites d,e,miss,color[3],any;

    Root(int c, Triple p, Triple u):c(c),p(p),u(u) {
        int v=top^c;
        for (int i=0; i<3; i++) {
            for (int x:bits[c]) for (int t:bits[p[i]]) {
                int z=c^x^t;
                if (x&u[i]) e.set(id[z]);
                else color[i].set(id[z]);
            }
            for (int y:bits[p[(i+1)%3]]) for (int z:bits[p[(i+2)%3]])
                color[i].set(id[v^y^z]);
        }
        for (int a:bits[p[0]]) for (int b:bits[p[1]]) for (int h:bits[p[2]])
            for (int x:bits[c]) d.set(id[v^a^b^h^x]);
        miss=d|e;
        miss.set(id[c]);
        any=color[0]|color[1]|color[2];
    }
};

// Permutations within each of the six groups at the first root allow
// the second five-set to take initial segments of these groups.
bool initial(const Root& f, int h) {
    for (int a:{f.p[0],f.p[1],f.p[2],f.u[0],f.u[1],f.u[2]}) {
        int t=a&h;
        if (t && ((a^t)&(t-1))) return false;
    }
    return true;
}

int layer_bound(const Root& f, Sites forced) {
    int available=89-int(forced.count());
    for (int z:sites) if (forced[id[z]]) {
        int a=weight(f.c&z);
        if (a==2 || a==3) available++;
    }
    return int((f.d|f.e).count())-available;
}

int six_set_bound(const Root& f, Sites forced) {
    vector<int> prices;
    for (int z:sites) if (f.d[id[z]]) {
        int x=f.c&z;
        for (int y:bits[f.c^x]) if (x<y) {
            int cost=0;
            for (int v:bits[z^x]) if (!forced[id[z^v^y]]) cost++;
            prices.push_back(cost);
        }
    }
    sort(prices.begin(),prices.end());
    int budget=2*(89-int(forced.count())), free=int(f.d.count());
    for (int t:prices) {
        if (budget<t) break;
        budget-=t;
        free-=2;
    }
    return free;
}

void compare(int i, int j) {
    int accepted=0, refined=0, largest=0, exceptional=0;
    int c=31;
    Triple p=parts[c][i].front();
    for (int a=0; a<=4; a++) for (int b=0; b<=4; b++) {
        int k=5-a-b;
        if (k<0 || k>4) continue;
        int r=(1<<a)-1, s=((1<<b)-1)<<a;
        Root f(c,p,{r,s,c^r^s});
        Sites ban[3];
        for (int l=0; l<3; l++) {
            ban[l]=f.any^f.color[l];
            for (int z:sites) if (f.color[l][id[z]]) ban[l]|=disjoint[z];
        }
        for (int h:sites) {
            if (weight(h&c)>=4 || f.miss[id[h]] || f.any[id[h]] || !initial(f,h)) continue;
            for (auto q:parts[h][j]) {
                // This dummy assignment imposes only the colored exterior
                // pairs in base.any. Use only base.d and base.any here.
                Root base(h,q,{h,h,h});
                if ((f.any&base.d).any() || (base.any&f.miss).any()) continue;
                if ((f.miss|base.d).count()>=89) continue;
                if (!(c&h) && (f.e&base.d).any()) continue;
                bool repeat=false;
                if ((f.d&base.d).any()) for (int z:sites)
                    if ((z&c&h) && f.d[id[z]] && base.d[id[z]]) repeat=true;
                if (repeat) continue;

                for (auto v:assignments[h]) {
                    Root g(h,q,v);
                    if ((g.any&f.miss).any() || (f.any&g.miss).any()) continue;
                    if (!(c&h) && (g.e&f.d).any()) continue;
                    Sites all=f.miss|g.miss;
                    if (all.count()>89) continue;
                    Triple perm={0,1,2};
                    bool compatible=false;
                    do {
                        if ((ban[0]&g.color[perm[0]]).none() &&
                            (ban[1]&g.color[perm[1]]).none() &&
                            (ban[2]&g.color[perm[2]]).none()) {
                            compatible=true;
                            break;
                        }
                    } while (next_permutation(perm.begin(),perm.end()));
                    if (!compatible) continue;
                    accepted++;
                    int overlap=int((f.miss&g.miss).count());
                    largest=max(largest,overlap);
                    if (p[0]!=q[0] || p[2]!=q[2] || (p[1]&q[1]))
                        exceptional=max(exceptional,overlap);
                    int target=excess[i]+excess[j]-single[i]*k-single[j]*weight(v[2]);
                    int n=max(layer_bound(f,all),layer_bound(g,all));
                    if (734*n<target) {
                        refined++;
                        n=max({n,six_set_bound(f,all),six_set_bound(g,all)});
                    }
                    assert(734*n>=target);
                }
            }
        }
    }
    cout << i << ' ' << j << " pairs " << accepted << " refined " << refined
         << " max " << largest << " other " << exceptional << endl;
}

int main() {
    setup();
    for (int i=2; i>=0; i--) for (int j=i; j>=0; j--) compare(i,j);
}
