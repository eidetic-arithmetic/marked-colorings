#pragma once
#include "eleven_types.hpp"

using Row = array<Family, 3>;
Family disjoint[V];
int interchange[N][N][V];

void prepare() {
    setup();
    for (int i = 0; i < V; ++i) {
        for (int j = 0; j < V; ++j)
            if (!(points[i] & points[j])) disjoint[i].set(j);
        for (int a = 0; a < N; ++a) for (int b = 0; b < N; ++b) {
            int mask = (1 << a) | (1 << b);
            int t = points[i] & mask;
            interchange[a][b][i] = (t && t != mask) ? index_of[points[i] ^ mask] : i;
        }
    }
}

int mass(const Row &d) {
    int s = 0;
    for (const auto &r : d) s += r.count();
    return s;
}

Row pay(const Row &d, const Family &f) {
    return {(d[0] & ~f) | d[1], (d[1] & ~f) | d[2], d[2] & ~f};
}

// May the last color cover all but k of the vertices? This is used
// only to prune. Any actual final family will be enumerated too.
bool one_color(Family r, int k) {
    if (k < 0) return false;
    int high = 0, v = 0, left = k;
    Family free = r;
    for (auto i = r._Find_first(); i < V; i = r._Find_next(i)) {
        int degree = (r & disjoint[i]).count();
        if (degree > high) high = degree, v = i;
        if (!free[i]) continue;
        auto j = (free & disjoint[i])._Find_first();
        if (j == V) continue;
        if (--left < 0) return false;
        free.reset(i).reset(j);
    }
    if (high <= 1) return true;
    r.reset(v);
    return one_color(r & ~disjoint[v], k - high) || one_color(r, k - 1);
}
