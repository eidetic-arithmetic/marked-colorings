// Antipodal cubics with two disjoint tetrahedron boundaries.
// Nick Etz and Jason Gray, with assistance from OpenAI models.
// See Two-Tetrahedra.md.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = __uint128_t;
using std::array;
using std::vector;

array<Mask,7> bit;

Mask flip(Mask x, int i) {
    return ((x&bit[i])>>(1<<i)) | ((x&~bit[i])<<(1<<i));
}

// All current vertices obtainable for a common flip order, grouped by
// words consisting of zeros, ones, or zeros followed by ones.
bool path(Mask h, int left, Mask zero, Mask one, Mask changed) {
    if (!left) return true;
    for (int r=left; r; r&=r-1) {
        int i=__builtin_ctz(r);
        Mask p=flip(zero,i);
        Mask z=p&~h, o=flip(one,i)&h, c=(p|flip(changed,i))&h;
        if ((z|o|c) && path(h,left^(1<<i),z,o,c)) return true;
    }
    return false;
}

bool defect(int x) {
    return __builtin_parity(x) ^ (x==0 || x==15);
}

int main() {
#ifdef NDEBUG
#error Enable assertions for this verification
#endif
    Mask base=0;
    for (int x=0; x<128; ++x) {
        if (defect(x&15)!=defect(x>>4)) base|=Mask(1)<<x;
        for (int i=0; i<7; ++i)
            if (x>>i&1) bit[i]|=Mask(1)<<x;
    }
    array<Mask,128> linear{};
    for (int i=1; i<128; ++i)
        linear[i]=linear[i&(i-1)]^bit[__builtin_ctz(i)];
    vector<Mask> quad{0};
    for (int i=0; i<7; ++i) for (int j=i+1; j<7; ++j) {
        if (j<3 || i>=4) continue;  // normalized by translation
        int count=quad.size();
        for (int z=0; z<count; ++z)
            quad.push_back(quad[z]^(bit[i]&bit[j]));
    }
    assert(quad.size()==32768);
    int tests=0, failures=0;
    for (Mask q:quad) for (int b=0; b<128; ++b) {
        ++tests;
        Mask h=base^q^linear[b];
        bool success=path(h,127,~h,h,0);
        // With no quadratic correction, choose the last coefficient
        // to make the eight-bit linear term have odd weight.
        int full=b|((1^__builtin_parity(b))<<7);
        bool exceptional=(q==0 && (!(full&15) || !(full&240)));
        assert(success!=exceptional);
        if (!success) ++failures;
    }
    std::cout << tests << " tests, " << failures << " failures\n";
}
