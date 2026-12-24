// Three colors on the six-cube. Weighted cover of the missed edges.
// See square-cover.md. Run through replay-square-cover.sh.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif

constexpr int limit = 10;
constexpr int mask[] = {1,3,2,6,4,5,0,7};
int rounded[1<<18];
int vertex[16], index_of[64], odd[64], full[16], misses[16][8];
uint64_t nodes[11], tests[5];

// Bits 0 to 5 and 6 to 11 describe the two ends of an antipodal pair.
int rate(int plus, int minus) {
    return (plus+1)/2+(minus+1)/2;
}

// At an even vertex and its opposite, count losses separately.
// One square can forgive at most two at just one of them.
int lower(int code) {
    int best = 12;
    for (int i : mask) {
        int plus = 0, minus = 0;
        for (int b = 0; b < 6; ++b) {
            int n = (code >> (3*b)) & 7;
            if (!(i & mask[b])) plus += n;
            if ((i | mask[b]) == 7) minus += n;
        }
        best = min(best, rate(plus,minus));
    }
    return best;
}

struct Price {
    int raw, bound;
};
Price cost(int i, int free) {
    Price p{12,12};
    for (int bits : misses[i]) {
        int x = bits & ~free;
        p.raw = min(p.raw, __builtin_popcount(x));
        p.bound = min(p.bound, rate(__builtin_popcount(x & 63), __builtin_popcount(x >> 6)));
    }
    return p;
}

Price current[16];
int forgiven[16];

// Settle the cost at v, or buy one more square with v on its diagonal.
// A settled pair is never allowed as the other endpoint.
void cover(int blocked, int t) {
    ++tests[t];
    int sum = 2*t, best = 0, v = -1;
    for (int i = 0; i < 16; ++i) {
        auto p = current[i];
        if (blocked >> i & 1) sum += p.raw;
        else {
            sum += p.bound;
            if (p.raw-p.bound > best) v = i, best = p.raw-p.bound;
        }
    }
    if (sum >= limit) return;
    assert(v >= 0);  // Otherwise all residual costs can be paid immediately.
    cover(blocked | 1<<v, t);
    if (t == 4) return;
    for (int w = 0; w < 16; ++w) if (v != w && !(blocked >> w & 1)) {
        int d = vertex[v] ^ vertex[w];
        bool opposite = __builtin_popcount(d) == 4;
        if (opposite) d ^= 63;
        assert(__builtin_popcount(d) == 2);
        for (int b = 0; b < 2; ++b) {
            int a = d << (6*b), c = d << (6*(b^opposite));
            int x = forgiven[v], y = forgiven[w];
            // If one half is already free, the other can use two single edges.
            if (!(a & ~x) || !(c & ~y)) continue;
            Price first = current[v], second = current[w];
            forgiven[v] = x | a;
            current[v] = cost(v,forgiven[v]);
            forgiven[w] = y | c;
            current[w] = cost(w,forgiven[w]);
            cover(blocked,t+1);
            current[v] = first; current[w] = second;
            forgiven[v] = x; forgiven[w] = y;
        }
    }
}

// With all odd palettes known, the even palettes are independent once
// a collection of squares has been chosen. Include empty and full here.
void check() {
    for (int i = 0; i < 16; ++i) {
        for (int a = 0; a < 8; ++a) {
            int lost = 0;
            for (int j = 0; j < 6; ++j) {
                int b = odd[vertex[i]^(1<<j)];
                if (!(mask[a] & mask[b])) lost |= 1<<j;
                if ((mask[a] | mask[b]) == 7) lost |= 64<<j;
            }
            misses[i][a] = lost;
        }
        current[i] = cost(i,0);
        assert(current[i].bound == rounded[full[i]]);
    }
    cover(0,0);
}

// The triple representatives contain coordinate zero. The first three
// updates are to their two-subsets, the last three to those of the complement.
int triples[10], around[10][6];
void search(int t) {
    int sum = 0;
    for (int code : full) sum += rounded[code];
    if (sum >= limit) return;
    ++nodes[t];
    if (t == 10) {
        check();
        return;
    }
    for (int a = 0; a < 6; ++a) {
        int b = (a+3)%6;
        odd[triples[t]] = a;
        odd[63^triples[t]] = b;
        for (int i = 0; i < 6; ++i) full[around[t][i]] += 1<<(3*(i < 3 ? a : b));
        search(t+1);
        for (int i = 0; i < 6; ++i) full[around[t][i]] -= 1<<(3*(i < 3 ? a : b));
    }
}

int main() {
    for (int code = 0; code < 1<<18; ++code) rounded[code] = lower(code);
    int p = 1, t = 0;
    for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j) {
        int x = (1<<i)|(1<<j);
        index_of[x] = p;
        vertex[p++] = x;
    }
    for (int i = 1; i < 6; ++i) for (int j = i+1; j < 6; ++j) {
        int x = 1|(1<<i)|(1<<j), k = 0;
        triples[t] = x;
        for (int b : {x,63^x})
            for (int s = b; s; s &= s-1) around[t][k++] = index_of[b^(s & -s)];
        assert(k == 6);
        ++t;
    }
    assert(p == 16 && t == 10);
    // Vertex zero and its opposite are clean. Set its palette to label 1.
    for (int r = 0; r <= 6; ++r) for (int s = 0; s <= min(r,6-r); ++s) {
        for (int i = 0; i < 6; ++i) {
            int a = i < s ? 0 : i >= 6-r ? 2 : 1;
            odd[1<<i] = a;
            odd[63^(1<<i)] = (a+3)%6;
        }
        for (int i = 0; i < 16; ++i) {
            int z = vertex[i];
            full[i] = 0;
            for (int j = 0; j < 6; ++j) if (!z || z>>j&1)
                full[i] += 1<<(3*odd[z^(1<<j)]);
        }
        search(0);
    }
    assert(nodes[10] == 326448);
    cout << "Prefixes";
    for (auto n : nodes) cout << " " << n;
    cout << "\nSquare search";
    for (auto n : tests) cout << " " << n;
    cout << endl;
}
