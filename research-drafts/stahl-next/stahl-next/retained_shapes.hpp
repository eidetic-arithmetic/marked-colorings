// Place large regular completions by their inclusion-minimal generators.
#pragma once
#include "regular.hpp"

constexpr int regular_size = 3*(N-3)*(N-4)/2 + N-3;
constexpr int catalog_cut = N == 12 ? 81 : 90;
Family extensions[1 << N];

struct Generated : Shape {
    int active = 0;
    vector<array<int,3>> finish[N];

    explicit Generated(const Type &t) : Shape(t) {
        // Use the order of the source cells from Type.
        Family f;
        for (int i = 0; i < N; ++i) for (auto [a,b,c] : t.completed[i])
            f.set(index_of[(1<<i) | (1<<a) | (1<<b) | (1<<c)]);

        Family copy;
        vector<int> minimal;
        for (int len = 2; len <= 4; ++len) for (int s = 1; s < (1 << N); ++s) {
            if (__builtin_popcount(s) != len || (extensions[s] & ~f).any()) continue;
            bool redundant = false;
            for (int m : minimal) if ((s & m) == m) redundant = true;
            if (redundant) continue;
            minimal.push_back(s);
            copy |= extensions[s];
            int last = 31-__builtin_clz(s);
            active = max(active, last+1);
            array<int,3> prior{N,N,N};  // N has zero image mask
            for (int p = s ^ (1<<last), j = 0; p; p &= p-1) prior[j++] = __builtin_ctz(p);
            finish[last].push_back(prior);
        }
        assert(copy == f && active > 0);
    }
};

vector<Generated> make_shapes(const vector<Type> &types) {
    for (int i = 0; i < V; ++i)
        for (int s = points[i]; s; s = (s-1) & points[i]) extensions[s].set(i);
    vector<Generated> result;
    result.reserve(types.size()-1);
    for (const auto &t : types) if (t.size <= regular_size) result.emplace_back(t);
    assert(result.size()+1 == types.size());
    return result;
}

template<class Visit>
struct Generate {
    const Generated &t;
    const Cells &groups;
    const Degrees &available;
    const Family &support, &forbidden;
    int slack;
    Visit &visit;
    int four_from = N;  // require four exceptions at points x >= four_from
    int used[N]{}, label[N]{}, image[N+1]{};

    // Single and pair shortfalls from one-eleven.md.
    bool allowed(int i, int x) const {
        int a = t.single[i] - available.single[x];
        if (a > slack) return false;
        if (x >= four_from && t.type.size - t.single[i] < 4) return false;
        for (int j = 0; j < i; ++j) {
            int y = label[j];
            int b = t.single[j] - available.single[y];
            int c = t.pair[i][j] - available.pair[x][y];
            if (max(0,c) + max(0,a-c) + max(0,b-c) > slack) return false;
        }
        return true;
    }

    void place(int i, int first, const Family &done) {
        int last = int(groups.size())-1, room = 0;
        while (last >= 0 && room + int(groups[last].size()) - used[last] < t.block[i]) {
            room += int(groups[last].size()) - used[last];
            --last;
        }
        for (int j = t.type.same[i] ? first : 0; j <= last; ++j) {
            if (used[j] == int(groups[j].size())) continue;
            int x = label[i] = groups[j][used[j]];
            if (!allowed(i, x)) continue;
            int bit = image[i] = 1 << x;
            Family f = done;
            if (!t.finish[i].empty()) {
                for (auto [a,b,c] : t.finish[i])
                    f |= extensions[bit | image[a] | image[b] | image[c]];
                if ((f & forbidden).any() || int((f & ~support).count()) > slack) continue;
            }
            ++used[j];
            if (i+1 == t.active) visit(f);
            else place(i+1, j, f);
            --used[j];
        }
    }
};
