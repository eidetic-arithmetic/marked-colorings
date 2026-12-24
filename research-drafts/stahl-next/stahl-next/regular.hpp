// Placement on the positive support, with single and pair degree tests.
// See the partial placement bounds in one-eleven.md.
#pragma once
#include "eleven_demand.hpp"

using Cells = vector<vector<int>>;

Cells refine(const Cells &groups, const Family &f) {
    Cells result;
    for (const auto &cell : groups) {
        int start = result.size();
        for (int x : cell) {
            auto same = [&](const vector<int> &c) {
                for (auto i = f._Find_first(); i < V; i = f._Find_next(i))
                    if (!f[interchange[c.front()][x][i]]) return false;
                return true;
            };
            auto it = find_if(result.begin()+start, result.end(), same);
            if (it == result.end()) result.push_back({x});
            else it->push_back(x);
        }
    }
    return result;
}

template<class Visit>
void place_regular(const vector<Shape> &shapes, int quota, int max_size,
                   const Family &support, const Cells &groups, Visit visit) {
    Degrees available;
    available.measure(support);
    for (const Shape &t : shapes) if (quota <= t.type.size && t.type.size <= max_size) {
        int waste = t.type.size-quota;
        auto allowed = [&](int i, const int image[]) {
            int x = __builtin_ctz(image[i]);
            int a = t.single[i]-available.single[x];
            if (a > waste) return false;
            for (int h = 0; h < i; ++h) {
                int y = __builtin_ctz(image[h]);
                int b = t.single[h]-available.single[y];
                int both = t.pair[i][h]-available.pair[x][y];
                if (max(0, both)+max(0, a-both)+max(0, b-both) > waste) return false;
            }
            return true;
        };
        Place<decltype(visit), decltype(allowed)> p{
            groups, t.type, support, support, visit, {}, {}, allowed, t.block};
        p.run(0, 0, waste, waste, {});
    }
}
