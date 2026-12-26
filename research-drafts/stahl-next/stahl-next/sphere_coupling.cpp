// Integer replay for Sphere-Coupling.md. C++17, assertions required.
#define FOUR_EXCHANGES_LIBRARY
#include "four_exchanges.cpp"
#include <cstdint>
using L=int64_t;
constexpr int w[]={-1,0,15980,15013,10538,14285,14754,18334,24590,
    19162,21344,26232,20811,16820,18615,10192,15090,19730,15316,
    21667,10000,98704,30000,65967,25000,30000,20000,30000};
constexpr int h[]={2861,9280,5911,9280,2861};
constexpr int d[]={0,5460,-13246,3342,6250};
constexpr L scale=10000;
constexpr L constant=28650, penalty=3312;

L choose(int n,int j) {
    if (j<0 || j>n) return 0;
    L x=1;
    for (int i=1; i<=j; ++i) x=x*(n-i+1)/i;
    return x;
}
// A common denominator for the three central sphere transitions.
L denominator(int n) {
    L D=1;
    for (int r=5; r<=n-5; ++r) D=lcm(D,choose(n,r)*r*(n-r));
    return D;
}
L middle(int n,int a) {
    L total=0, D=denominator(n);
    for (int r=5; r<=n-5; ++r)
        for (int y=0; y<=r; ++y)
            total+=choose(a,y)*choose(n-a,r-y)*abs(n*y-r*a)*
                    (D/(choose(n,r)*r*(n-r)));
    return total;
}
void stars() {
    for (int a=0; a<=11; ++a)
        assert(77*middle(11,a)<=40*denominator(11));
    for (int a=0; a<=12; ++a) {
        L sum=0;
        for (int y=0; y<=4; ++y)
            sum+=h[y]*choose(a,y)*choose(12-a,4-y);
        assert(middle(12,a)*scale*choose(12,4)<=sum*denominator(12));
    }
}
// Verify linear bounds on the spectral levels. Each summand of
// the last sum is rounded upwards even when its coefficient is negative.
void spectrum() {
    for (int m : {10,11}) {
        L peak=INT64_MIN;
        for (int j=0; j<=m; ++j) {
            if (m==11 && j%2==0) continue;
            L den[5]{}, num[5]{};
            for (int t=1; t<=4; ++t) {
                L z=0,b=choose(m,t)*choose(m,t);
                for (int i=0; i<=min(t,j); ++i)
                    z+=(i%2?-1:1)*choose(j,i)*
                        choose(m-j+i,t)*choose(m-i,t-i);
                den[t]=2*b;
                num[t]=b-z;
            }
            L sum=0;
            constexpr int c[]={0,38,1,11,15};
            for (int t=1; t<=4; ++t) {
                L value=(m==10?scale*c[t]:d[t])*num[t];
                sum+=value/den[t]+(value%den[t]>0);
            }
            if (m==10) {
                assert(21*scale+sum<=48*11545);
                if (j>0 && j%2==0)
                    assert(225*num[2]>=76*den[2]);
            } else assert(sum<=1300);
            peak=max(peak,sum);
        }
        cout<<"dimension "<<m<<" maximum ceiling sum "<<peak<<endl;
    }
}
void local_bounds() {
    classes();
    int least=100000000;
    for_each_marking([&](int cut,int cost,int*,int *label){
        int slack=d[4]*cut-2*int(scale)*cost;
        for (int i=0; i<8; ++i) slack+=w[label[i]];
        assert(slack>=0);
        least=min(least,slack);
    });
    cout<<", least slack "<<least<<endl;

    const auto pairings=matchings();
    int triple[20],n=0;
    for (int i=0; i<64; ++i) if (pc(i)==3) triple[n++]=i;
    constexpr L D=16200000;
    static_assert(D%960==0 && D%30==0 && D%(5625*90)==0);
    L gap=INT64_MAX;
    for (int f=0; f<(1<<19); ++f) {
        int cut[4]{};
        for (int i=0; i<20; ++i) for (int j=0; j<i; ++j)
            if (bit(f,i)!=bit(f,j)) ++cut[pc(triple[i]^triple[j])/2];
        L t=0, score=0;
        for (auto &p : pairings) score+=p.average64(f,w);
        for (int mask=0; mask<64; ++mask) if (pc(mask)==2) {
            int a=0,b=0;
            for (int j=0; j<20; ++j) if (bit(f,j)) {
                a+=((mask&triple[j])==mask);
                b+=((mask&triple[j])==0);
            }
            t+=h[a]+h[b];
        }
        L excess=(D/45)*cut[3]*(10-cut[3])
                    -(D/(5625*90))*1292*(90-cut[1]);
        L bound=D*constant+(D/90)*(d[1]*cut[1]+d[2]*cut[2]+9*d[3]*cut[3]);
        L slack=bound-(D/960)*score-(D/30)*t-penalty*excess;
        assert(slack>=0);
        gap=min(gap,slack);
    }
    cout<<"six points: "<<(1<<19)<<" patterns, least slack "<<gap<<endl;
}
int main() {
    stars();
    spectrum();
    local_bounds();
}
