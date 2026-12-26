// A matching avoiding short lists. See Five-Lift-Skip.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <set>
#include <vector>

using Mask = std::array<unsigned long long, 3>;
constexpr int d = 1 << 10, P = 2 * d - 1;
constexpr std::array<int, 3> rows = {7 | d, 56 | d, 960};
using Matching = std::array<int, 5>;

std::vector<Matching> cubes;
std::vector<Mask> through[192];
Mask full;
int capacity;
long long calls;

void match(int free, Matching pairs = {}, int count = 0) {
    if (free == 0) {
        assert(count == 5);
        for (int r : rows) {
            bool hit = false;
            for (int p : pairs)
                if ((p & r) == p) hit = true;
            if (!hit) return;
        }
        cubes.push_back(pairs);
        return;
    }
    int a = free & -free;
    for (int b = 1; b <= d; b *= 2)
        if ((free ^ a) & b) {
            pairs[count] = a | b;
            match(free ^ a ^ b, pairs, count + 1);
        }
}

// A set occurs in a full choice iff it contains no whole pair.
Mask hits(int t) {
    Mask result = {};
    for (int i = 0; i < int(cubes.size()); ++i) {
        bool ok = true;
        for (int p : cubes[i])
            if ((p & t) == p) ok = false;
        if (ok) result[i / 64] |= 1ULL << (i % 64);
    }
    return result;
}

Mask remove_hits(Mask a, Mask b) {
    return {a[0] & ~b[0], a[1] & ~b[1], a[2] & ~b[2]};
}

int size(Mask a) {
    return __builtin_popcountll(a[0]) + __builtin_popcountll(a[1])
           + __builtin_popcountll(a[2]);
}

bool cover(Mask left, int k) {
    ++calls;
    int count = size(left);
    if (!count) return true;
    if (count > capacity * k) return false;
    int j = 0;
    while (!left[j]) ++j;
    int first = 64 * j + __builtin_ctzll(left[j]);
    for (Mask option : through[first])
        if (cover(remove_hits(left, option), k - 1)) return true;
    return false;
}

void verify(int y) {
    cubes.clear();
    match(P ^ y);
    assert(cubes.size() <= 192);
    full = hits(0);
    capacity = 0;
    std::set<Mask> sites, fours;
    std::map<std::array<int, 4>, Mask> representatives[6];
    for (int t = 1; t <= P; ++t) {
        int r = __builtin_popcount(t);
        if (t & y || r < 2 || r > 5) continue;
        Mask h = hits(t);
        if (r == 5) sites.insert(h);
        if (r == 4) fours.insert(h);
        std::array<int, 4> key;
        for (int i = 0; i < 3; ++i)
            key[i] = __builtin_popcount(t & rows[i]) + 8 * bool(y & rows[i]);
        if (key[0] > key[1]) std::swap(key[0], key[1]);
        key[3] = bool(d & t);
        representatives[r][key] = h;
    }
    for (auto &v : through) v.clear();
    for (Mask h : sites) {
        capacity = std::max(capacity, size(h));
        for (int i = 0; i < int(cubes.size()); ++i)
            if (h[i / 64] >> (i % 64) & 1) through[i].push_back(h);
    }
    calls = 0;
    for (int r = 2; r <= 5; ++r)
        for (auto [key, first] : representatives[r]) {
            Mask left = remove_hits(full, first);
            assert(!cover(left, 2 * r - 3));
            if (r == 4)
                for (Mask second : fours)
                    assert(!cover(remove_hits(left, second), 2));
        }
    std::printf("%d %zu %d %lld\n", y, cubes.size(), capacity, calls);
}

int main() {
#ifdef NDEBUG
#error "Enable assertions"
#endif
    std::puts("omitted bit, matchings, single-site capacity, recursive calls");
    for (int y : {1, 64, d}) verify(y);
}
