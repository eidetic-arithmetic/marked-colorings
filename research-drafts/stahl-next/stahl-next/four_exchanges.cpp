// Integer replay for Four-Exchanges.md. C++17, assertions required.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif

using namespace std;
int bit(int x, int i) { return (x >> i) & 1; }
int pc(int x) { return __builtin_popcount(unsigned(x)); }

struct Square {
    int a,b,c,d; // opposite corners a,d and b,c
    bool alternating(int f) const {
        return bit(f,a)==bit(f,d) && bit(f,b)==bit(f,c) && bit(f,a)!=bit(f,b);
    }
};
struct Cube {
    int n,s, index[16][16]{};
    vector<Square> sq;
    explicit Cube(int dimension): n(dimension), s(1<<n) {
        // Order by free-coordinate mask, then by least vertex.
        for (int j=0; j<s; ++j) if (pc(j)==2)
            for (int x=0; x<s; ++x) if (!(j&x)) {
                index[x][j]=int(sq.size());
                sq.push_back({x, x|(j&-j), x|(j&(j-1)), x|j});
            }
    }
    int alternating(int f) const {
        int w=0;
        for (int i=0; i<int(sq.size()); ++i)
            if (sq[i].alternating(f)) w |= 1<<i;
        return w;
    }

    // Coordinate permutation, bit translation, global color reversal.
    template<class F> void group(F visit) const {
        vector<int> perm(n);
        iota(perm.begin(),perm.end(),0);
        do {
            for (int u=0; u<s; ++u) {
                int p[16],q[24];
                for (int x=0; x<s; ++x) {
                    p[x]=u;
                    for (int i=0; i<n; ++i) p[x]^=bit(x,i)<<perm[i];
                }
                for (int t=0; t<int(sq.size()); ++t) {
                    auto [a,b,c,d]=sq[t];
                    q[t]=index[p[a]&p[d]][p[a]^p[d]];
                }
                for (int flip : {0,1}) visit(p,q,flip);
            }
        } while (next_permutation(perm.begin(),perm.end()));
    }
};
const Cube c3(3), c4(4);

int id[256][64];
const int score[] = { -1, // classes start at 1
    0,28,40,40,38,42,44,60,58,28,60,46,31,52,35,39,52,45,
    52,69,144,72,80,60,135,48,72
};
const int other[] = { -1,
    0,54,76,48,48,70,88,117,88,57,120,60,66,96,49,84,108,50,
    104,44,192,156,192,132,132,120,144
};
void classes() {
    int count=0;
    for (int f=0; f<256; ++f) {
        int w=c3.alternating(f);
        for (int z=0; z<64; ++z) if ((z&w)==z && !id[f][z]) {
            ++count;
            c3.group([&](int *p,int *q,int flip){
                int g=0,b=0;
                for (int i=0; i<8; ++i) g|=(bit(f,i)^flip)<<p[i];
                for (int i=0; i<6; ++i) if (bit(w,i)) b|=(bit(z,i)^flip)<<q[i];
                assert((b & ~c3.alternating(g))==0);
                assert(!id[g][b] || id[g][b]==count);
                id[g][b]=count;
            });
        }
    }
    assert(count==27);
}

struct Pairing {
    int vertex[8], extra[6][2];
    int average64(int mask, const int *weights) const {
        int sum=0;
        int f=0, fixed=0, random=0;
        for (int x=0; x<8; ++x) f |= bit(mask,vertex[x]) << x;
        for (int i=0; i<6; ++i) if (c3.sq[i].alternating(f)) {
            int a=bit(mask,extra[i][0]), b=bit(mask,extra[i][1]);
            if (a==b) fixed |= a<<i;
            else random |= 1<<i;
        }
        for (int u=random; ; u=(u-1)&random) {
            int k=id[f][fixed|u];
            assert(k);
            sum += weights[k]*(64>>pc(random));
            if (!u) break;
        }
        return sum;
    }
};

vector<Pairing> matchings() {
    int index[64], n=0;
    for (int i=0; i<64; ++i) if (pc(i)==3) index[i]=n++;
    vector<Pairing> pairings;
    array<int,6> p{0,1,2,3,4,5};
    do {
        if (p[0]>p[1] || p[2]>p[3] || p[4]>p[5]
            || p[0]>p[2] || p[2]>p[4]) continue;
        Pairing match{};
        int t[8]{};
        for (int x=0; x<8; ++x) {
            for (int j=0; j<3; ++j) t[x] |= 1 << p[2*j+bit(x,j)];
            match.vertex[x] = index[t[x]];
        }
        for (int i=0; i<6; ++i) {
            auto [a,b,c,d]=c3.sq[i];
            int common=t[a]&t[d];
            match.extra[i][0]=index[common|(t[a]^t[b])];
            match.extra[i][1]=index[common|(t[a]^t[c])];
        }
        pairings.push_back(match);
    } while (next_permutation(p.begin(),p.end()));
    assert(n==20 && pairings.size()==15);
    return pairings;
}

void test_six() {
    const auto pairings=matchings();
    int triple[20],n=0;
    for (int i=0; i<64; ++i) if (pc(i)==3) triple[n++]=i;
    int tight=0, tight2=0;
    for (int f=0; f<(1<<19); ++f) {
        int cut[4]{}, sum=0, second=0;
        for (int i=0; i<20; ++i) for (int j=0; j<i; ++j)
            if (bit(f,i)!=bit(f,j)) ++cut[pc(triple[i]^triple[j])/2];
        for (const auto &m : pairings) {
            sum+=m.average64(f,score);
            second+=m.average64(f,other);
        }
        int slack=32*(1890+38*cut[1]+cut[2]+99*cut[3])-3*sum;
        int slack2=32*(1728+96*cut[1]+24*cut[2]+216*cut[3])-3*second;
        assert(slack>=0 && slack2>=0);
        tight+=(slack==0);
        tight2+=(slack2==0);
    }
    cout<<"six points: "<<(1<<19)<<" patterns, tight "<<tight<<" "<<tight2<<endl;
}

// Sum of the eight opposite distances, allowing free diagonals.
int distance_sum(int f,int w,int z,int *dist=nullptr) {
    if (pc(w)==24) {
        // All four edges of every square cost one. Each diagonal
        // costs zero or two. Try the six middle vertices.
        int zero[16]{};
        for (int i=0; i<24; ++i) {
            auto [a,b,c,d]=c4.sq[i];
            int x=a,y=d;
            if (bit(f,a)!=bit(z,i)) x=b,y=c;
            zero[x]|=1<<y;
            zero[y]|=1<<x;
        }
        int total=0;
        for (int x=0; x<8; ++x) {
            int a=zero[x], b=zero[15-x];
            int d=(a&b) ? 0 : ((a|b) ? 2 : 4);
            if (dist) dist[x]=d;
            total+=d;
        }
        return total;
    }
    int cost[16][16]{};
    for (int x=0; x<16; ++x) for (int j=0; j<4; ++j) {
        int y=x^(1<<j);
        cost[x][y]=bit(f,x)^bit(f,y);
    }
    for (int i=0; i<24; ++i) {
        auto [a,b,c,d]=c4.sq[i];
        for (auto [x,y] : {pair(a,d), pair(b,c)})
            cost[x][y]=cost[y][x]=bit(w,i) ?
                2*(bit(z,i)^bit(f,x)) : (bit(f,x)^bit(f,y));
    }
    for (int t : {3,4}) {
        for (int x=0; x<16; ++x) for (int y=x+1; y<16; ++y) {
            int mask=x^y;
            if (pc(mask)!=t) continue;
            int best=5;
            for (int a=(mask-1)&mask; a; a=(a-1)&mask)
                best=min(best,cost[x][x^a]+cost[x^a][y]);
            cost[x][y]=cost[y][x]=best;
        }
    }
    int total=0;
    for (int x=0; x<8; ++x) {
        if (dist) dist[x]=cost[x][15-x];
        total+=cost[x][15-x];
    }
    return total;
}

// Insert bit t at position j to embed a facet.
int embed(int x,int j,int t) {
    int p=(1<<j)-1;
    return (x&p) | (t<<j) | ((x&~p)<<1);
}
template<class F> void for_each_marking(F check) {
    bool seen[65536]{};
    long long total=0;
    int count=0;
    for (int f=0; f<65536; ++f) if (!seen[f]) {
        c4.group([&](int *p,int*,int flip) {
            int g=0;
            for (int i=0; i<16; ++i) g|=(bit(f,i)^flip)<<p[i];
            seen[g]=true;
        });
        ++count;
        int w=c4.alternating(f), cut=0;
        for (int x=0; x<8; ++x) cut+=bit(f,x)^bit(f,15-x);
        int face[8]{}, which[8][6];
        for (int j=0; j<8; ++j) {
            auto lift=[=](int x){return embed(x,j/2,j%2);};
            for (int x=0; x<8; ++x) face[j]|=bit(f,lift(x))<<x;
            for (int i=0; i<6; ++i) {
                auto [a,b,c,d]=c3.sq[i];
                int y=c4.index[lift(a)][lift(a)^lift(d)];
                which[j][i]=y;
                assert(c3.sq[i].alternating(face[j])==bit(w,y));
            }
        }
        for (int z=w; ; z=(z-1)&w) {
            ++total;
            int dist[8], label[8];
            int cost=distance_sum(f,w,z,dist);
            for (int j=0; j<8; ++j) {
                int mark=0;
                for (int i=0; i<6; ++i) mark|=bit(z,which[j][i])<<i;
                int k=id[face[j]][mark];
                assert(k);
                label[j]=k;
            }
            check(cut,cost,dist,label);
            if (!z) break;
        }
    }
    cout<<"four-cubes: "<<count<<" sign orbits, "<<total
        <<" markings";
}

void test_four() {
    long long tight=0,tight2=0;
    for_each_marking([&](int cut,int cost,int*,int *label){
        int slack=15*cut-48*cost, slack2=30*cut-96*cost;
        for (int j=0; j<8; ++j) {
            slack+=score[label[j]];
            slack2+=other[label[j]];
        }
        assert(slack>=0 && slack2>=0);
        tight+=(slack==0);
        tight2+=(slack2==0);
    });
    cout<<", tight "<<tight<<" "<<tight2<<endl;
}
#ifndef FOUR_EXCHANGES_LIBRARY
int main() {
    classes();
    test_six();
    test_four();
}
#endif
