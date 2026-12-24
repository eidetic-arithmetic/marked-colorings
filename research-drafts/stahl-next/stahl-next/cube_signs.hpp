#pragma once
// Odd signs on the two parity halves of a six-cube.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;

using Vec = array<int,6>;
using Table = array<int,32>;
constexpr int words = 1<<16;
int vertex[2][16];   // antipodal representatives on the two parity halves
Vec linear[2][words];  // 16 times the conditional linear coefficient vector

int sign(int mask, int bit) { return mask>>bit & 1 ? -1 : 1; }

int dot(const Vec &a, const Vec &b) {
    int d = 0;
    for (int i = 0; i < 6; ++i) d += a[i]*b[i];
    return d;
}

void init() {
    for (int x = 0; x < 32; ++x) vertex[__builtin_parity(x)][x/2] = x;
    for (int e : {0,1}) for (int f = 0; f < words; ++f)
        for (int j = 0; j < 16; ++j) for (int i = 0; i < 6; ++i)
            linear[e][f][i] += sign(f,j)*sign(vertex[e][j],i);
}

// Normalize just the function on the even half. Permuting the six
// coordinates or changing an even number of their signs preserves it
// as a domain and acts by a bijection on odd-half assignments.
vector<int> representatives() {
    vector<bool> seen(words);
    vector<int> out;
    for (int f = 0; f < words; ++f) if (!seen[f]) {
        out.push_back(f);
        Vec p{0,1,2,3,4,5};
        do {
            for (int mask = 0; mask < 64; ++mask) if (!__builtin_parity(mask)) {
                int g = 0;
                for (int j = 0; j < 16; ++j) {
                    int y = mask;
                    for (int i = 0; i < 6; ++i)
                        if (vertex[0][j]>>i & 1) y ^= 1<<p[i];
                    // On replacing y by its antipode also flip the value.
                    int flip = y>>5;
                    if (flip) y ^= 63;
                    g |= (((f>>j & 1)^flip) << (y/2));
                }
                seen[g] = true;
            }
        } while (next_permutation(p.begin(), p.end()));
    }
    assert(count(seen.begin(), seen.end(), true) == words);
    return out;
}
