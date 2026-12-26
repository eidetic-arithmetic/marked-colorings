// Integer replay for Twelve-Pairs.md.
#define FOUR_EXCHANGES_LIBRARY
#include "four_exchanges.cpp"

namespace {
const int weight[] = {-1, // 27 marked three-cube classes in four_exchanges.cpp
    0,88,106,23,95,83,81,96,58,20,120,100,70,86,49,61,59,57,
    58,46,146,241,381,114,104,92,114
};

void diagonals() {
    int least=100000;
    for_each_marking([&](int cut,int,int *dist,int *label){
        // The cross distances are 1 and 3, or 2 and 2.
        int first=0, second=0, sum=0;
        for (int i=0; i<8; ++i) {
            sum+=weight[label[i]];
            for (int j=0; j<i; ++j) {
                int v=min(dist[i],dist[j]);
                if (pc(i^j)==2) second+=v;
                else first+=v;
            }
        }
        int slack=6*(sum+101*cut)-3*94*first-4*67*second;
        assert(slack>=0);
        least=min(least,slack);
    });
    cout<<", least slack "<<least<<endl;
}

int potential(int y,int x) {
    if (y==1) {
        if (x==11) return -2;
        if (x==52) return 4;
        if (x==63) return -1;
    }
    if (y==3) {
        if (x==30) return 2;
        if (x==32) return -3;
        if (x==33) return -2;
        if (x==62) return 3;
    }
    return 0;
}

int square_term(int f,const int *idx) {
    int y=0,x=0,z=0,t=0;
    for (int i=0; i<4; ++i) y|=bit(f,idx[15^(1<<i)])<<i;
    for (int i=0; i<16; ++i) if (pc(i)==2) {
        x|=bit(f,idx[i|16])<<t;
        z|=bit(f,idx[i|32])<<t;
        ++t;
    }
    int a=potential(y,x), b=potential(y,z);
    return a*(a+10*b);
}

void six_points() {
    int triple[20],idx[64],n=0;
    for (int i=0; i<64; ++i) if (pc(i)==3) {
        idx[i]=n;
        triple[n++]=i;
    }
    int d[20][20];
    for (int i=0; i<20; ++i) for (int j=0; j<20; ++j)
        d[i][j]=pc(triple[i]^triple[j])/2;
    const auto pairs=matchings();
    array<int,6> p{0,1,2,3,4,5};
    vector<array<int,20>> perm;
    do {
        array<int,20> s{};
        for (int i=0; i<n; ++i) {
            int a=0;
            for (int j=0; j<6; ++j) a|=bit(triple[i],j)<<p[j];
            s[i]=idx[a];
        }
        perm.push_back(s);
    } while (next_permutation(p.begin(),p.end()));
    assert(perm.size()==720 && pairs.size()==15);
    static bool seen[1<<20];
    int count=0,least=1000000;
    for (int f=0; f<(1<<20); ++f) if (!seen[f]) {
        ++count;
        int square=0;
        for (const auto &s : perm) {
            int g=0,rev=0;
            for (int i=0; i<20; ++i) {
                g|=bit(f,s[i])<<i;
                rev|=bit(f,s[i])<<(19-i);
            }
            for (int u : {g,rev}) for (int h : {u,u^((1<<20)-1)}) {
                seen[h]=true;
                square+=square_term(h,idx);
            }
        }
        int sum=0;
        for (const auto &q : pairs) sum+=q.average64(f,weight);

        // Shortest path costs on all triples, in order of distance.
        int g[20][20]{}, C[4]{}, T[4]{};
        for (int r=1; r<=3; ++r) for (int i=0; i<20; ++i)
            for (int j=0; j<i; ++j) if (d[i][j]==r) {
                int c=bit(f,i)^bit(f,j);
                C[r]+=c;
                int best=4;
                for (int k=0; k<20; ++k) if (d[i][k]==1 && d[k][j]==r-1)
                    best=min(best,(bit(f,i)^bit(f,k))+g[k][j]);
                assert(best<=r);
                g[i][j]=g[j][i]=best;
                T[r]+=best;
            }
        // All contributions scaled up by 2880.
        int slack=2880*162+32*((29-82)*C[1]-72*C[2]-49*T[2])
            +288*(48*C[3]-14*T[3])-3*sum-square;
        assert(slack>=0);
        least=min(least,slack);
    }
    assert(count==690);
    cout<<"six points: "<<count<<" orbits, least slack "<<least<<endl;
}

long long choose(int n,int k) {
    if (k<0 || k>n) return 0;
    long long value=1;
    for (int i=1; i<=k; ++i) value=value*(n+1-i)/i;
    return value;
}
void levels(int m,int d) {
    long long den=1;
    for (int i=1; i<=4; ++i) den=lcm(den,2*choose(m,i)*choose(m,i));
    assert(den<=1000000000);
    long long high=0;
    for (int j=1; j<=m; j+=2) {
        long long b[5]{};
        for (int i=1; i<=4; ++i) {
            long long u=choose(m,i),v=u*u;
            for (int t=0; t<=j; ++t) {
                long long a=choose(m-j,i-t);
                v-=(t%2 ? -1 : 1)*choose(j,t)*a*a;
            }
            b[i]=(den/(2*u*u))*v;
        }
        long long A=-12*b[1]-85*b[2]-80*b[3]+322*b[4];
        long long B=162*den+29*b[1]-72*b[2]+48*b[3]+101*b[4];
        assert(m*A>=866*den && m*B<(2*d+1)*866*den);
        high=max(high,B);
    }
    auto h=gcd(high,den);
    cout<<"m = "<<m<<", largest upper multiplier "<<high/h<<"/"<<den/h<<endl;
}
}
int main() {
    levels(12,1);
    levels(20,2);
    classes();
    six_points();
    diagonals();
}
