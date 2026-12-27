// Integer lower bounds on the disjointness graph of pairs. See Opposite-Fives.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <utility>
#include <vector>

using namespace std;
using Row = array<int, 16>;
using Table = array<Row, 16>;
using Key = array<int, 6>;
constexpr int scale = 10000, penalty = 200;

int first(int s) { return s/4; }
int second(int s) { return s%4; }
int bit(int c) { return c ? 1 << c : 0; }
int loss(int s) { return !first(s) + !second(s); }
bool conflict(int i, int j) {
    return (bit(first(i)) & bit(second(j))) || (bit(second(i)) & bit(first(j)));
}

struct Choice { int x, k, price; };

// Two pairs of extensions. Each pair must be compatible across
// the center state, and avoid the complementary site's color v.
vector<Choice> choices(int y, int z, int state, int v) {
    Table best;
    for (auto &row : best) row.fill(penalty);
    for (int i = 0; i < 16; ++i) if ((y >> i & 1) && !conflict(state, i)) {
        for (int j = 0; j < 16; ++j) if ((z >> j & 1) && !conflict(state, j)) {
            int x = bit(first(i)) | bit(first(j));
            int k = bit(second(i)) | bit(second(j));
            if (!((x | k) & bit(v)))
                best[x][k] = min(best[x][k], loss(i) + loss(j));
        }
    }
    vector<Choice> out;
    for (int x = 0; x < 16; x += 2)
        for (int k = 0; k < 16; k += 2)
            if (best[x][k] < penalty) out.push_back({x, k, best[x][k]});
    return out;
}

map<Key, Table> cache;

const Table &directed(Key key) {
    auto it = cache.find(key);
    if (it != cache.end()) return it->second;
    Table &table = cache[key];
    for (auto &row : table) row.fill(penalty);
    auto [mu, mv, a, b, c, d] = key;
    for (int u = 0; u < 4; ++u) if (mu >> u & 1) {
        for (int v = 0; v < 4; ++v) if ((mv >> v & 1) && !(bit(u) & bit(v))) {
            vector<Choice> left[16], right[16];
            for (int i = 0; i < 16; ++i) {
                int mask = bit(first(i)) | bit(second(i));
                if (!(mask & bit(u))) left[i] = choices(a, b, i, v);
                if (!(mask & bit(v))) right[i] = choices(c, d, i, u);
            }
            for (int i = 0; i < 16; ++i) for (int j = 0; j < 16; ++j) {
                if (conflict(i, j)) continue;
                int low = penalty;
                for (auto y : left[i]) for (auto z : right[j])
                    if (!(y.x & z.k) && !(y.k & z.x))
                        low = min(low, y.price + z.price);
                table[i][j] = min(table[i][j], low + 4*((!u) + (!v)));
            }
        }
    }
    return table;
}

struct Edge { int a, b; Table table; };
struct Cell { int a, b, x, k; Key key; };

long long compute(int rounds) {
    Cell cells[100];
    map<pair<int, int>, Key> keys;
    for (auto &cell : cells) {
        cin >> cell.a >> cell.b >> cell.x >> cell.k;
        for (auto &v : cell.key) cin >> v;
        assert(cin);
        keys[{cell.a, cell.b}] = cell.key;
    }
    assert(keys.size() == 100);
    vector<Edge> edges;
    for (int a = 0; a < 100; ++a) for (int b = a+1; b < 100; ++b) {
        Cell A = cells[a], B = cells[b];
        if ((A.a & B.a) || (A.b & B.b)) continue;
        auto &forward = directed(keys.at({A.a, B.b}));
        auto &backward = directed(keys.at({B.a, A.b}));
        edges.push_back({a, b, {}});
        auto &table = edges.back().table;
        for (int i = 0; i < 16; ++i) for (int j = 0; j < 16; ++j) {
            int val = forward[i][j] + backward[j][i] + 4*(loss(i) + loss(j));
            if (!(A.x >> first(i) & 1) || !(A.k >> second(i) & 1) ||
                !(B.x >> first(j) & 1) || !(B.k >> second(j) & 1))
                val = penalty;
            table[i][j] = scale*min(val, penalty);
        }
    }
    assert(edges.size() == 450);

    // Move integer costs between a vertex state and the corresponding
    // row or column on an edge. Every total assignment cost is invariant.
    Row vertex[100] = {};
    for (int iter = 0; iter < rounds; ++iter) {
        for (auto &e : edges) for (int side = 0; side < 2; ++side) {
            Row &cost = vertex[side ? e.b : e.a];
            for (int i = 0; i < 16; ++i) {
                int low = 1 << 30;
                for (int j = 0; j < 16; ++j)
                    low = min(low, e.table[side ? j : i][side ? i : j]);
                int delta = (cost[i] - low)/2;
                cost[i] -= delta;
                for (int j = 0; j < 16; ++j)
                    e.table[side ? j : i][side ? i : j] += delta;
            }
        }
    }
    long long sum = 0;
    for (auto &v : vertex) sum += *min_element(v.begin(), v.end());
    for (auto &e : edges) {
        int low = 1 << 30;
        for (auto &row : e.table) for (int y : row) low = min(low, y);
        sum += low;
    }
    return sum;
}

int main() {
    int u, a, w, b, outside;
    while (cin >> u >> a >> w >> b >> outside) {
        int rounds = (u == 1 && a == 4 && w == 2 && b == 3) ? 500 : 15;
        long long result = compute(rounds) + 36LL*scale*outside;
        cout << u << ' ' << a << ' ' << w << ' ' << b << ' ' << result << '\n';
    }
}
