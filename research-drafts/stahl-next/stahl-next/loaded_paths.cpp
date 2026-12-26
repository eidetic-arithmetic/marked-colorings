// g++ -std=c++17 -O2 loaded_paths.cpp -o /tmp/loaded-paths
// leancap-run /tmp/loaded-paths
#include <algorithm>
#include <array>
#include <iostream>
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
    constexpr int copies = 20;
    int tight = 0;
    for (int mask = 0; mask < (1 << 19); ++mask) {
        int cost[90], cut[4] = {};
        for (int i = 0; i < 20; ++i) {
            for (int j = 0; j < i; ++j) {
                int d = ((mask >> i) ^ (mask >> j)) & 1;
                cut[dist[i][j]] += d;
                if (dist[i][j] == 1) cost[edge[i][j]] = d;
            }
        }

        int best[10], via[90][10];
        for (auto& row : via) std::fill(row, row + 10, 4);
        for (int i = 0; i < 10; ++i) {
            best[i] = 3;
            for (Path p : paths[i]) {
                int d = cost[p[0]] + cost[p[1]] + cost[p[2]];
                best[i] = std::min(best[i], d);
                for (int e : p) via[e][i] = std::min(via[e][i], d);
            }
        }

        int load[10] = {}, total = 0;
        for (int e = 0; e < 90; ++e) {
            // Buy a separate path through this edge. Break ties by load.
            int take = -1, least = 1000;
            for (int i = 0; i < 10; ++i) {
                if (load[i] >= copies || via[e][i] == 4) continue;
                int score = copies * (via[e][i] - best[i]) + load[i];
                if (score < least) {
                    take = i;
                    least = score;
                }
            }
            if (take < 0) return 1;
            ++load[take];
            total += via[e][take];
        }
        for (int i = 0; i < 10; ++i)
            total += (copies - load[i]) * best[i];
        int slack = copies * (19 * cut[1] + 8 * cut[2] + 63 * cut[3])
                  - 162 * total;
        if (slack < 0) {
            std::cerr << "failed at " << mask << " slack " << slack << '\n';
            return 1;
        }
        tight += (slack == 0);
    }
    std::cout << (1 << 19) << " patterns, " << copies
              << " paths per pair, tight " << tight << '\n';
}
