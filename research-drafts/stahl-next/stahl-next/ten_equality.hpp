#pragma once
// All reductions within budget. See Matching-46.md and Eleven-Deficits.md.
namespace Equality {
long long records, distributions, sizes[12];
using Caps = array<array<int,32>,6>;
struct Reductions {
    Caps caps{};
    Vec reduction{};
    void check() {
        ++distributions;
        if (R == 11) {
            // A site is a direction and the five bits away from it.
            // Presence, rather than multiplicity, must cover the layer.
            uint64_t present[6]{};
            int total=0;
            for (int i=0; i<6; ++i) for (int j=0; j<32; ++j) {
                int deficit=reduction[i]-caps[i][j];
                if (deficit<=0) continue;
                total+=deficit;
                int x=vertex[0][j/2] ^ (j%2 ? 63 : 0);
                present[i] |= uint64_t(1) << (x & ~(1<<i));
            }
            assert(10<=total && total<=11);
            ++sizes[total];
            for (int i=0; i<6; ++i) if (__builtin_popcountll(present[i])>=10) {
                for (int y=0; y<64; ++y) if (!(y>>i & 1)) {
                    int count=0;
                    for (int x=0; x<64; ++x)
                        if ((present[i]>>x & 1) && __builtin_popcount(x^y)==2) ++count;
                    if (count==10) return;
                }
            }
            assert(false);
        }
        int direction = -1, size=0, count[6]{};
        int lost[10]{};
        for (int i=0; i<6; ++i) for (int j=0; j<32; ++j) {
            int deficit = reduction[i]-caps[i][j];
            if (deficit <= 0) continue;
            assert(deficit==1 && size<10);
            assert(direction<0 || direction==i);
            direction=i;
            // An antipodal pair of edges is indexed by an even vertex
            // representative. Reversing all deficits preserves overlaps.
            int x=vertex[0][j/2];
            if (j%2) x ^= 63;
            lost[size++]=x & ~(1<<i);
        }
        assert(size==10);
        for (int i=0; i<10; ++i) for (int j=0; j<i; ++j)
            ++count[__builtin_popcount(lost[i]^lost[j])];
        assert(count[2]==30 && count[4]==15);
        bool layer=false;
        for (int y=0; y<64; ++y) if (!(y>>direction & 1)) {
            bool good=true;
            for (int x:lost) if (__builtin_popcount(x^y)!=2) good=false;
            if (good) layer=true;
        }
        assert(layer);
    }

    void visit(int i, int left, int loss) {
        if (i==6) {
            if (left==0) {
                assert(10<=loss && loss<=R);
                check();
            }
            return;
        }
        for (int r=0; r<=left && r<=R-loss; ++r) {
            int paid=loss;
            for (int cap:caps[i]) paid+=max(0,r-cap);
            if (paid>R) break;
            reduction[i]=r;
            visit(i+1,left-r,paid);
        }
    }
};

void check_all(int d, const Edges &D) {
    ++records;
    Reductions test;
    int need=3-d;
    for (int i=0; i<6; ++i) {
        auto &costs=test.caps[i];
        for (int j=0; j<16; ++j) {
            int x=vertex[0][j];
            int v=int(D[i]>>(4*j)&15)-1, t=(H[x]+H[x^(1<<i)])/2;
            costs[2*j]=v+t;
            costs[2*j+1]=v-t;
        }
        int top=*max_element(costs.begin(),costs.end());
        need+=top;
        for (int &v:costs) {
            assert((top-v)%2==0);
            v=(top-v)/2;
        }
    }
    assert(need>0 && need%2==0);
    auto before=distributions;
    test.visit(0,need/2,0);
    assert(distributions>before);
}
} // namespace Equality
