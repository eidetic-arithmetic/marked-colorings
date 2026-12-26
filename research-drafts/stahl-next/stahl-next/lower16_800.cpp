// Four extensions from 800 members. See Lower-Eight-Hundred.md.
// Run with assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "This checker requires assertions"
#endif

using namespace std;
namespace {
constexpr int maxg = 410;
int binom[17][17], K[maxg+1][11][5];

void shadows() {
    for (int n=0; n<=16; ++n) for (int i=0; i<=n; ++i)
        binom[n][i] = i && i<n ? binom[n-1][i-1]+binom[n-1][i] : 1;
    for (int g=1; g<=maxg; ++g) for (int k=7; k<=10; ++k)
        for (int t=1; t<=4; ++t) {
            int a=g;
            for (int i=0; i<=t && a; ++i) {
                int n=16;
                while (binom[n][k-i]>a) --n;
                K[g][k][t] += binom[n][t-i];
                a -= binom[n][k-i];
            }
        }
}

// Forbidden counts on avoiding both, through just one or through both.
// Complement rank k, shadow rank t. Inputs d,b,r are two degrees and
// their codegree in g sets.
array<int,4> parts(int k,int t,int g,int d,int b,int r) {
    int a=d-r, c=b-r, u=g-d-b+r;
    assert(a>=0 && c>=0 && u>=0 && r>=0);
    return {max({K[r][k][t], K[a][k-1][t], K[c][k-1][t], K[u][k-2][t]}),
            max(K[c][k-1][t-1], K[u][k-2][t-1]),
            max(K[a][k-1][t-1], K[u][k-2][t-1]),
            K[u][k-2][t-2]};
}

using Pool = vector<pair<int,int>>;
constexpr pair<int,int> ratios[] = {
    {0,1},{1,0},{1,1},{1,2},{2,3},{3,4},{5,6},{6,5},{4,3},{3,2},{2,1},{3,1}};
constexpr pair<int,int> slopes[] = {
    {0,0},{1,5},{4,5},{1,7},{1,1},{2,5},{3,1},{0,5},{0,1000},{1,100},{0,20},{10,50}};

struct Test {
    int g, D;
    vector<int> degrees;
    Test(int g):g(g),D(565+g) {
        assert(287+K[287][10][4]>1001);
        for (int d=0; d<=min(g,286); ++d) {
            int A=max(K[d][10][4],K[g-d][9][4]);
            if (d+A<=1001 && A+K[g-d][9][3]<=D) degrees.push_back(d);
        }
    }

    Pool against(int d,int cap) const {
        Pool out;
        for (int b: degrees) if (b<=cap)
            for (int r=max(0,d+b-g); r<=min(d,b); ++r) {
                auto [n,y,z,p]=parts(10,4,g,d,b,r);
                if (n+y+z+p<=D && d+n+z<=1001 && b+n+y<=1001)
                    out.emplace_back(b,r);
            }
        return out;
    }

    // m remaining degrees and codegrees with prescribed sums U and R.
    bool fits(const Pool& source,int cap,int m,int U,int R,int bill) const {
        Pool pool;
        for (auto [b,r]:source)
            if (b<=cap && b>=U-(m-1)*cap) pool.emplace_back(b,r);
        if (pool.empty()) return false;
        for (auto [a,c]:ratios) {
            int low=10000000, high=-10000000;
            for (auto [b,r]:pool) {
                low=min(low,a*b-c*r);
                high=max(high,a*b-c*r);
            }
            if (m*low>a*U-c*R || m*high<a*U-c*R) return false;
        }
        for (auto [a,c]:slopes) {
            int low=10000000;
            for (auto [b,r]:pool) low=min(low,K[g-b][9][3]-a*b-c*r);
            if (m*low>bill-a*U-c*R) return false;
        }
        return true;
    }

    void verify() const {
        for (int d:degrees) if (15*d>=5*g) {
            Pool main=against(d,d);
            int bill=4*D-K[g-d][9][3];
            if (!fits(main,d,14,5*g-d,4*d,bill)) continue;
            if (g>=287) {
                assert(g>=370 && d<=231);
                continue;
            }
            for (auto [b,r]:main) if (r<g && d+14*b>=5*g) {
                int U=5*g-d-b, B=bill-K[g-b][9][3];
                if (!fits(main,b,13,U,4*d-r,B)) continue;
                Pool second=against(b,d);
                if (!fits(second,d,14,5*g-b,4*b,4*D-K[g-b][9][3])) continue;
                assert(!fits(second,b,13,U,4*b-r,B));
            }
        }
    }
};

void diversity() {
    for (int g=58; g<410; ++g) {
        if (K[g][10][4]>565+g) continue;
        if (g<287) assert(g<=76 || (95<=g && g<=121) || g>=140);
        Test(g).verify();
    }
    assert(1365-K[370][10][4]<=440);
    assert(1365-K[410][10][4]<=431);
    assert(231+364-K[370-231][9][3]<=375);
    for (long long f=800; f<=1365; ++f) {
        // Degree variance, multiplied by 182*4368*16.
        long long low=f-671, d=min(431LL,f-410);
        long long req=16*1001*(490*f*f-28*4368*f);
        assert(req > 182*4368*(16*d-5*f)*(5*f-16*low));
        long long cap=440LL*440+(375+low)*(5*f-440)-15*375*low;
        if (low<=375)
            assert(req > 182*4368*(16*cap-25*f*f));
    }
    cout << "At least 58 exceptions forces a common pair and at most 286.\n";
}

void pair_union(int g,int k,int t,int cap,int room,int bound) {
    for (int a=0; a<=cap; ++a) for (int b=0; b<=a; ++b)
        for (int r=max(0,a+b-g); r<=b; ++r) {
            auto [n,y,z,p]=parts(k,t,g,a,b,r);
            if (n+y+z+p<=room) assert(a+b-r<=bound);
        }
}

void residual() {
    for (int g=58; g<=76; ++g)
        pair_union(g,10,4,38,565+g,31);
    for (int g=95; g<=121; ++g) {
        pair_union(g,10,4,38,565+g,40);
        pair_union(g-66,9,3,27,136+(g-66),19);
    }
    for (int g=31; g<=38; ++g) assert(K[g][10][4]-g>=456);
    cout << "Residual two-point union bounds 31, 40, 19.\n";
}

void charge() {
    for (int n=12; n<=15; ++n) {
        int best=0;
        for (int l=0; l<=n-4; ++l) for (int b=0; b<=n-l; ++b)
            for (int h=0; h<=n-l-b; ++h) for (int t=0; t<=n-l-b-h; ++t) {
                int u=max(h,4-b);
                if (t+l+b+u>n) continue;
                int cost=429*n-220*l+97*u+10*h+27*(n-l-b-u-t);
                if (cost<=5187)
                    best=max(best,12*n-11*l-10*b+h-t);
            }
        cout << n << " classes, at most " << best << " errors.\n";
        assert(best<126);
    }
}
}

int main() {
    shadows();
    diversity();
    residual();
    charge();
}
