// Perfect matchings on twelve points and canonical lists of four-sets.
#pragma once
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;

using Row = vector<int>;
using Matchings = bitset<10395>;
Matchings retained[1<<12];
int total;
vector<int> fours, fives;
vector<int> extras[1<<12];

void pairings(int left, array<int,12> &mate) {
    if (!left) {
        assert(total < int(retained[0].size()));
        int peers[1<<12]{};
        for (int f = 1; f < (1<<12); ++f) {
            peers[f] = peers[f & (f-1)] | (1 << mate[__builtin_ctz(f)]);
            if (!(peers[f] & f)) retained[f].set(total);
        }
        ++total;
        return;
    }
    int i = __builtin_ctz(left);
    left ^= 1<<i;
    for (int bits = left; bits; bits &= bits-1) {
        int j = __builtin_ctz(bits);
        mate[i] = j;
        mate[j] = i;
        pairings(left ^ (1<<j), mate);
    }
}

// Lexicographically first list of row masks under permutations of
// the rows and the twelve points. Blocks run from low to high bits.
Row canonical(const Row &h) {
    int t = h.size();
    Row best(t,4096), v(t);
    auto visit = [&](auto &self, int i, int used, const Row &blocks) -> void {
        if (i == t) {
            best = min(best,v);
            return;
        }
        int least = 4096, choices = 0;
        for (int j = 0; j < t; ++j) if (!(used>>j & 1)) {
            int mask = 0, shift = 0;
            for (int block : blocks) {
                int weight = __builtin_popcount(block & h[j]);
                mask |= ((1<<weight)-1) << shift;
                shift += __builtin_popcount(block);
            }
            if (mask < least) {
                least = mask;
                choices = 0;
            }
            if (mask == least) choices |= 1<<j;
        }
        v[i] = least;
        if (lexicographical_compare(best.begin(), best.begin()+i+1,
                                    v.begin(), v.begin()+i+1)) return;
        for (; choices; choices &= choices-1) {
            int j = __builtin_ctz(choices);
            Row next;
            for (int block : blocks) {
                if (block & h[j]) next.push_back(block & h[j]);
                if (block & ~h[j]) next.push_back(block & ~h[j]);
            }
            self(self, i+1, used | (1<<j), next);
        }
    };
    visit(visit,0,0,{4095});
    return best;
}

// The new row must use the lowest available bits of each cell.
bool first_in_cells(const Row &h, int x) {
    for (int bits = x; bits; bits &= bits-1) {
        int j = __builtin_ctz(bits);
        int earlier = (1<<j)-1;
        for (int a : h) earlier &= (a>>j & 1) ? a : ~a;
        if (earlier & ~x) return false;
    }
    return true;
}

int frequency(int f, const Matchings &pool) {
    return (pool & retained[f]).count();
}

int most(const Row &sites, const Matchings &pool) {
    int peak = 0;
    for (int f : sites) peak = max(peak,frequency(f,pool));
    return peak;
}
