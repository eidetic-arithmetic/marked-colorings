#pragma once
// Signed coordinate permutations of the six-cube, acting on odd signs.
#include "cube_signs.hpp"
#include <cstdint>

using Word = uint32_t;
int half(Word w, int e) { return w>>(16*e) & 65535; }
int at(Word w, int x) {
    int flip = x>>5;
    if (flip) x ^= 63;
    return sign(half(w,__builtin_parity(x)),x/2)*(flip ? -1 : 1);
}
Word exchange(Word w) { return (w<<16)|(w>>16); } // flip coordinate zero

namespace Orbit {
// Each map preserving parity acts on each 16-bit half by a permutation
// followed by XOR with a mask. Tabulate the two bytes separately.
struct Map {
    int bits[2][2][256], mask[2], src[2][16];
    int apply(int f, int e) const {
        return mask[e]^bits[e][0][f&255]^bits[e][1][f>>8];
    }
    int inverse(int f, int e) const {
        int w = f^mask[e], result = 0;
        for (int i = 0; i < 16; ++i) result |= ((w>>i)&1)<<src[e][i];
        return result;
    }
};
vector<Map> maps;
int rep[words], from[words];
vector<int> fix[words];

void build() {
    Vec p{0,1,2,3,4,5};
    do {
        for (int m = 0; m < 64; ++m) if (!__builtin_parity(m)) {
            Map a{};
            for (int e : {0,1}) {
                for (int i = 0; i < 16; ++i) {
                    int y = m;
                    for (int j = 0; j < 6; ++j)
                        if (vertex[e][i]>>j & 1) y ^= 1<<p[j];
                    if (y>>5) y ^= 63, a.mask[e] |= 1<<i;
                    int k = a.src[e][i] = y/2;
                    a.bits[e][k/8][1<<(k%8)] |= 1<<i;
                }
                for (auto &b : a.bits[e]) for (int k = 1; k < 256; ++k)
                    b[k] = b[k&(k-1)] | b[k&-k];
            }
            maps.push_back(a);
        }
    } while (next_permutation(p.begin(),p.end()));
    fill(begin(rep),end(rep),-1);
    for (int w = 0; w < words; ++w) if (rep[w] < 0) {
        for (int i = 0; i < int(maps.size()); ++i) {
            int a = maps[i].apply(w,0);
            rep[a] = w;
            from[a] = i;
            assert(maps[i].inverse(a,0) == w);
            if (a == w) fix[w].push_back(i);
        }
    }
}

// Move the even half back to its representative and minimize the other
// half under the stabilizer. Also try interchanging the two halves.
Word norm(Word w) {
    int a = half(w,0), b = half(w,1), f = rep[a];
    int c = maps[from[a]].inverse(b,1), best = c;
    for (int i : fix[f]) best = min(best,maps[i].apply(c,1));
    return Word(f)|(Word(best)<<16);
}
Word key(Word w) { return min(norm(w),norm(exchange(w))); }

Word transform(Word w, int i) {
    if (i&1) w = exchange(w);
    const auto &m = maps[i/2];
    return m.apply(half(w,0),0)|(Word(m.apply(half(w,1),1))<<16);
}
}
