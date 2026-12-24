// Group matchings by the number of retained four-sets.
#pragma once
#include "matching_sites.hpp"

using Pools = array<Matchings,3>;

// Among pairings hitting x (and y if nonzero), use a nonempty union of
// pools retaining i four-sets. A retained four-set costs at most four.
bool works(const Pools &before, int x, int y, int h) {
    Pools after;
    array<int,3> budget;
    Matchings hit = ~retained[x];
    if (y) hit &= ~retained[y];
    for (int i = 0; i <= 2; ++i) {
        after[i] = before[i] & hit;
        budget[i] = (10-4*i)*int(after[i].count());
        if (budget[i] && h < 10-4*i) return true;
    }
    for (int mask : {1,3,2,7,5,6,4}) {
        int b = 0;
        Matchings pool;
        for (int i = 0; i <= 2; ++i) if (mask>>i & 1) {
            b += budget[i];
            pool |= after[i];
        }
        if (!b) continue;
        bool ok = true;
        for (int f : fives) if (h*frequency(f,pool) >= b) {
            ok = false;
            break;
        }
        if (ok) return true;
    }
    return false;
}

Pools split(const Row &a) {
    Pools pool;
    pool[0].set();
    for (int q : a) for (int i = 2; i >= 0; --i) {
        pool[i] &= ~retained[q];
        if (i) pool[i] |= pool[i-1] & retained[q];
    }
    return pool;
}
