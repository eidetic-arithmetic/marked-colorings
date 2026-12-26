// Enumerate the positive-cost inactive rows of Winding-Rows.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <utility>
#include <vector>

namespace {
using Edge = std::pair<int,int>;
using Counts = std::array<int,7>;

std::vector<Edge> pairs, free_edges;
Counts color, neighbors, labels;
long long total[22][10]{};
int largest[22][10]{};

int weight(int bits) { return __builtin_popcount(static_cast<unsigned>(bits)); }

void finish(int next, int degree, int price) {
    if (next != static_cast<int>(free_edges.size())) {
        auto [i,j] = free_edges[next];
        int old_i = labels[i], old_j = labels[j];
        for (int c : {1, 2, 4}) {
            if (c == color[i]) continue;
            labels[i] = old_i | c;
            labels[j] = old_j | c;
            finish(next+1, degree, price);
        }
        labels[i] = old_i;
        labels[j] = old_j;
        return;
    }
    int z_minus_p = 0;
    for (auto [i,j] : pairs) {
        if ((neighbors[i] >> j) & 1) continue;
        if (labels[i] == labels[j]) continue;
        int a = weight(labels[i]), b = weight(labels[j]);
        if (a == 1 && b == 1) ++z_minus_p;
        if (a == 2 && b == 2) --z_minus_p;
    }
    ++total[degree][price];
    largest[degree][price] = std::max(largest[degree][price], z_minus_p);
}

void enumerate(int a, int b) {
    int points[8]{};
    for (int i = 0; i < 7; ++i) {
        color[i] = i < a ? 1 : (i < a+b ? 2 : 4);
        points[color[i]] |= 1 << i;
    }
    for (int mask = 0; mask < (1 << 21); ++mask) {
        int degree = weight(mask);
        if (degree > 17) continue; // No isolated point in the labeled graph.
        labels.fill(0);
        neighbors.fill(0);
        free_edges.clear();
        for (int x = ((1 << 21)-1)^mask; x; x &= x-1) {
            auto [i,j] = pairs[__builtin_ctz(static_cast<unsigned>(x))];
            neighbors[i] |= 1 << j;
            neighbors[j] |= 1 << i;
            if (color[i] == color[j]) free_edges.push_back({i,j});
            else {
                int c = 7 ^ color[i] ^ color[j];
                labels[i] |= c;
                labels[j] |= c;
            }
        }
        if (*std::min_element(neighbors.begin(), neighbors.end()) == 0) continue;

        int price = 0;
        bool active = false;
        for (auto [i,j] : pairs) {
            if (color[i] == color[j]) continue;
            int common = neighbors[i] & neighbors[j];
            int rainbow = common & points[7 ^ color[i] ^ color[j]];
            if (rainbow && ((neighbors[i] >> j) & 1)) {
                active = true;
                break;
            }
            price += std::min(weight(rainbow), weight(common ^ rainbow));
        }
        if (active || !price) continue;
        assert(price <= 9);
        finish(0, degree, price);
    }
}
} // namespace

int main() {
    for (auto& row : largest) std::fill_n(row, 10, -22);
    for (int i = 0; i < 7; ++i)
        for (int j = i+1; j < 7; ++j) pairs.push_back({i,j});
    for (auto [a,b] : {Edge{5,1}, Edge{4,2}, Edge{3,3}, Edge{3,2}})
        enumerate(a,b);
    for (int bound : {6, 7, 11, 21}) {
        std::cout << bound;
        long long count = 0;
        for (int w = 1; w <= 9; ++w) {
            int best = -22;
            for (int d = 0; d <= bound; ++d) {
                best = std::max(best, largest[d][w]);
                count += total[d][w];
            }
            if (best == -22) std::cout << " -";
            else std::cout << ' ' << best;
        }
        std::cout << "   " << count << '\n';
    }
}
