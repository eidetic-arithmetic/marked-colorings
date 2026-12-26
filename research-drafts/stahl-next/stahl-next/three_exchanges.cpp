// g++ -O2 -std=c++17 three_exchanges.cpp -o /tmp/three-exchanges
// leancap-run /tmp/three-exchanges
#include <algorithm>
#include <array>
#include <iostream>
#include <limits>
#include <vector>

struct Path {
    int a, b, c, d;
};

int main() {
    // Vertices in increasing mask order. Opposites have indices i and 19-i.
    std::vector<int> triples;
    for (int x = 0; x < 64; ++x)
        if (__builtin_popcount(x) == 3) triples.push_back(x);
    if (triples.size() != 20) return 1;
    int dist[20][20];
    for (int i = 0; i < 20; ++i)
        for (int j = 0; j < 20; ++j)
            dist[i][j] = __builtin_popcount(triples[i] ^ triples[j]) / 2;

    std::array<std::vector<Path>, 10> paths;
    for (int i = 0; i < 10; ++i) {
        int end = 19 - i;
        if (dist[i][end] != 3) return 1;
        for (int j = 0; j < 20; ++j)
            for (int k = 0; k < 20; ++k)
                if (dist[i][j] == 1 && dist[j][k] == 1 && dist[k][end] == 1)
                    paths[i].push_back({i, j, k, end});
        if (paths[i].size() != 36) return 1;
    }

    int least = std::numeric_limits<int>::max(), tight = 0;
    // A simultaneous color reversal preserves all the counts.
    for (int mask = 0; mask < (1 << 19); ++mask) {
        auto change = [mask](int i, int j) {
            return ((mask >> i) ^ (mask >> j)) & 1;
        };
        int cut[4] = {};
        for (int i = 0; i < 20; ++i)
            for (int j = i+1; j < 20; ++j)
                cut[dist[i][j]] += change(i, j);
        int total = 0;
        for (const auto& family : paths) {
            int best = 3;
            for (Path p : family) {
                int cost = change(p.a, p.b) + change(p.b, p.c) + change(p.c, p.d);
                best = std::min(best, cost);
            }
            total += best;
        }
        int slack = 19 * cut[1] + 8 * cut[2] + 63 * cut[3] - 162 * total;
        if (slack < 0) {
            std::cerr << "failed on " << mask << " with slack " << slack << '\n';
            return 1;
        }
        least = std::min(least, slack);
        tight += (slack == 0);
    }
    std::cout << (1 << 19) << " patterns, least slack " << least
              << ", tight " << tight << '\n';
}
