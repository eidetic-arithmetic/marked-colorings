// Check (3) of Mixed-Diagonals.md on every graph on seven vertices.
#include <algorithm>
#include <cassert>
#include <cstdio>

int main() {
    int endpoints[21], disjoint[21] = {}, inside[128] = {}, outside[128] = {};
    int pairs = 0;
    for (int i = 0; i < 7; ++i)
        for (int j = 0; j < i; ++j)
            endpoints[pairs++] = (1 << i) | (1 << j);
    for (int i = 0; i < pairs; ++i) {
        for (int j = 0; j < pairs; ++j)
            if (!(endpoints[i] & endpoints[j])) disjoint[i] |= 1 << j;
        for (int t = 0; t < 128; ++t) {
            if ((endpoints[i] & t) == endpoints[i]) inside[t] |= 1 << i;
            if (!(endpoints[i] & t)) outside[t] |= 1 << i;
        }
    }
    int minimum = 10000;
    for (int g = 0; g < (1 << pairs); ++g) {
        int degree[7] = {}, count[7] = {}, D = 0, C = 0, P = 0;
        for (int e = 0; e < pairs; ++e) {
            if (!(g & (1 << e))) continue;
            D += __builtin_popcount(g & disjoint[e]);
            for (int i = 0; i < 7; ++i)
                if (endpoints[e] & (1 << i)) ++degree[i];
        }
        for (int d : degree) ++count[d];
        for (int t = 0; t < 128; ++t) {
            if (__builtin_popcount(t) != 3) continue;
            int k = __builtin_popcount(g & inside[t]);
            if (k == 0) C += __builtin_popcount(g & outside[t]);
            if (k == 2) ++P;
        }
        int adjusted = 3 * D - C - 4 * P - 30 * (count[6] - count[0])
            - 30 * (count[5] - count[1]) - 20 * (count[4] - count[2]);
        minimum = std::min(minimum, adjusted);
    }
    std::printf("%d graphs, minimum %d\n", 1 << pairs, minimum);
    assert(minimum == 20);
}
