// g++ -std=c++17 -O2 nine_routes.cpp -o /tmp/nine-routes
// leancap-run /tmp/nine-routes
#include <algorithm>
#include <array>
#include <iostream>
#include <utility>
#include <vector>

int main() {
    std::vector<int> triples;
    for (int x = 0; x < 64; ++x)
        if (__builtin_popcount(x) == 3) triples.push_back(x);
    int dist[20][20], edge[20][20], next = 0;
    for (int i = 0; i < 20; ++i) {
        for (int j = 0; j < 20; ++j) {
            dist[i][j] = __builtin_popcount(triples[i] ^ triples[j]) / 2;
            if (j < i && dist[i][j] == 1)
                edge[i][j] = edge[j][i] = next++;
        }
    }
    if (next != 90) return 1;

    // One class of paths for each complementary pair.
    using Path = std::array<int, 3>;
    std::array<std::vector<Path>, 10> paths;
    for (int i = 0; i < 10; ++i) {
        int end = 19 - i;
        for (int j = 0; j < 20; ++j)
            for (int k = 0; k < 20; ++k)
                if (dist[i][j] == 1 && dist[j][k] == 1 && dist[k][end] == 1)
                    paths[i].push_back({edge[i][j], edge[j][k], edge[k][end]});
        if (dist[i][end] != 3 || paths[i].size() != 36) return 1;
    }
    constexpr int copies = 9;
    // Paths crossing each edge, indexed by complementary pair and path.
    std::vector<std::pair<int,int>> through[90];
    for (int i = 0; i < 10; ++i)
        for (int j = 0; j < 36; ++j)
            for (int e : paths[i][j]) through[e].emplace_back(i,j);
    int tight = 0, latest = 0;
    for (int mask = 0; mask < (1 << 19); ++mask) {
        int cost[90], cut[4] = {};
        for (int i = 0; i < 20; ++i) {
            for (int j = 0; j < i; ++j) {
                int d = ((mask >> i) ^ (mask >> j)) & 1;
                cut[dist[i][j]] += d;
                if (dist[i][j] == 1) cost[edge[i][j]] = d;
            }
        }

        int best[10], change[10][36];
        for (int i = 0; i < 10; ++i) {
            best[i] = 3;
            for (int j = 0; j < 36; ++j) {
                Path p = paths[i][j];
                int d = cost[p[0]] + cost[p[1]] + cost[p[2]];
                change[i][j] = d;
                best[i] = std::min(best[i], d);
            }
        }

        // Try cyclic starts of the edge list until a cover passes.
        auto attempt = [&](int start) {
            bool seen[90] = {};
            int load[10] = {}, total = 0;
            for (int t = 0; t < 90; ++t) {
                int e = (t + start) % 90;
                if (seen[e]) continue;
                int a = -1, b = -1, least = 1000;
                for (auto [i,j] : through[e]) {
                    if (load[i] == copies) continue;
                    int repeated = 0;
                    for (int f : paths[i][j]) repeated += seen[f];
                    int score = 100 * (change[i][j] - best[i])
                              + 10 * repeated + load[i];
                    if (score < least) {
                        a = i;
                        b = j;
                        least = score;
                    }
                }
                if (a < 0) return -1;
                for (int f : paths[a][b]) seen[f] = true;
                ++load[a];
                total += change[a][b];
            }
            for (bool ok : seen) if (!ok) return -1;
            for (int i = 0; i < 10; ++i)
                total += (copies - load[i]) * best[i];
            return copies * (19 * cut[1] + 8 * cut[2] + 63 * cut[3])
                 - 162 * total;
        };
        int start = 0;
        while (start < 90 && attempt(start) < 0) ++start;
        if (start == 90) {
            std::cerr << "no cover for pattern " << mask << '\n';
            return 1;
        }
        latest = std::max(latest, start);
        tight += attempt(start) == 0;
    }
    std::cout << (1 << 19) << " patterns, " << copies
              << " paths per pair, latest start " << latest
              << ", tight " << tight << '\n';
}
