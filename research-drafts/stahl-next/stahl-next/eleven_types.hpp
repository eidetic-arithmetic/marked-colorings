// Shared four-set universe. Default to the lists from large_eleven.py.
#pragma once
#ifdef NDEBUG
#error "The checks require assertions."
#endif
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <algorithm>
#include <fstream>
#include <iostream>
#include <vector>
#include <type_traits>

using namespace std;
#ifdef RETAINED_ORDER
constexpr int N = RETAINED_ORDER;
static_assert(N == 12 || N == 13);
#elif defined(SMALL_MARKED_ORDER)
constexpr int N = SMALL_MARKED_ORDER;
static_assert(N == 9 || N == 10);
#else
constexpr int N = 11;
#endif
constexpr int V = N*(N-1)*(N-2)*(N-3)/24;
using Family = bitset<V>;
int index_of[1 << N], points[V];
Family star[N];
vector<Family> nine;

void setup() {
    int v = 0;
    for (int x = 0; x < (1 << N); ++x) if (__builtin_popcount(x) == 4) {
        points[v] = x;
        index_of[x] = v;
        for (int i = 0; i < N; ++i) if (x >> i & 1) star[i].set(v);
        ++v;
    }
    assert(v == V);
    for (int i = 0; i < N; ++i) for (int j = 0; j < i; ++j)
        nine.push_back(~(star[i] | star[j]));
}

struct Type {
    int tau, size;
    Family family;
    vector<vector<int>> cells;
    bool same[N]{};   // same cell as the previous point in placement order
    vector<array<int, 3>> completed[N];

    Type(int t, int n, istream &in) : tau(t), size(n) {
        if constexpr (N >= 12) assert((t == 2 || t == 3) && n >= (N == 12 ? 81 : 90)
                                      && n <= (N == 12 ? 131 : 165));
        else if constexpr (N == 11) assert((t == 2 || t == 3) && 67 <= n && n <= 101);
        else assert(t == 2 && 49 <= n && n <= 70);
        vector<int> sets(n);
        for (int &x : sets) {
            in >> x;
            assert(in && 0 < x && x < (1 << N) && __builtin_popcount(x) == 4);
            family.set(index_of[x]);
        }
        assert(int(family.count()) == n);
        // Every permutation within a cell preserves this family.
        for (int i = 0; i < N; ++i) {
            auto fits = [&](const vector<int> &cell) {
                int mask = (1 << i) | (1 << cell.front());
                for (int x : sets)
                    if ((x & mask) && (x & mask) != mask && !family[index_of[x ^ mask]])
                        return false;
                return true;
            };
            auto it = find_if(cells.begin(), cells.end(), fits);
            if (it == cells.end()) cells.push_back({i});
            else it->push_back(i);
        }
        int order[N], k = 0;
        for (const auto &cell : cells) for (int i : cell) {
            same[k] = i != cell.front();
            order[i] = k++;
        }
        for (int x : sets) {
            int a[4], count = 0;
            for (int i = 0; i < N; ++i) if (x >> i & 1) a[count++] = order[i];
            sort(a, a + 4);
            completed[a[3]].push_back({a[0], a[1], a[2]});
        }
    }
};

inline vector<Type> read_types(const char *path, int cut = 68) {
    ifstream in(path);
    int tau, size;
    vector<Type> types;
    while (in >> tau >> size) types.emplace_back(tau, size, in);
    if constexpr (N >= 12) {
        assert(cut == (N == 12 ? 81 : 90));
        assert(in.eof() && types.size() == (N == 12 ? 278 : 721));
        assert(types[0].size == (N == 12 ? 131 : 165));
    } else {
        assert(cut == 67 || cut == 68);
        assert(in.eof() && types.size() == (cut == 67 ? 296 : 293));
        assert(types[0].size == 101);
    }
    assert(types.back().size == cut);
    constexpr int regular_cap = 3*(N-3)*(N-4)/2 + N-3;
    for (size_t i = 1; i < types.size(); ++i)
        assert(types[i].size <= regular_cap && types[i].size <= types[i-1].size);
    return types;
}

// Place one family, in cell order. The two quotas are on two
// supports, which need not exhaust the vertex set.
template<class Accept, class Allowed = nullptr_t>
struct Place {
    const vector<vector<int>> &cells;
    const Type &type;
    const Family &small, &full;
    Accept accept;
    int image[N]{}, used[N]{};
    Allowed allowed{};
    const int *block = nullptr;

    void run(int i, int from, int a, int b, Family f) {
        if (a < 0 || b < 0) return;
        if (i == N) {
            accept(f);
            return;
        }
        int last = int(cells.size())-1;
        if (block) {
            // Within one source cell all further indices are nondecreasing.
            int room = 0;
            while (last >= 0 && room + int(cells[last].size()) - used[last] < block[i]) {
                room += int(cells[last].size()) - used[last];
                --last;
            }
        }
        for (int j = type.same[i] ? from : 0; j <= last; ++j) {
            if (used[j] == int(cells[j].size())) continue;
            int bit = image[i] = 1 << cells[j][used[j]];
            if constexpr (!is_same_v<Allowed, nullptr_t>)
                if (!allowed(i, image)) continue;
            int l = a, r = b;
            Family add;
            for (auto [x, y, z] : type.completed[i]) {
                int v = index_of[bit | image[x] | image[y] | image[z]];
                if (!small[v] && --l < 0) break;
                if (!full[v] && --r < 0) break;
                add.set(v);
            }
            if (l < 0 || r < 0) continue;
            ++used[j];
            run(i + 1, j, l, r, f | add);
            --used[j];
        }
    }
};
