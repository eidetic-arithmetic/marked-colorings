// Mixed components on two common points. See Three-Point-Components.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <utility>
#include <vector>

using namespace std;
using Row = array<int, 3>;
using Component = vector<Row>;
constexpr int full = 1023;
constexpr int colors = 14; // 2, 4, 8. A miss is 1.
array<int, 1024> weight;
array<vector<int>, 1024> bits, disjoint;
array<vector<int>, 11> layer;
int peak, change;
long long anchors = 0, nodes = 0, leaves = 0, kept = 0;
set<Component> output;

// A row lists three masks of exterior points. Try all color orders.
// Order vertices by the counts of the three colors, then try all ties.
Component canonical(const Component &rows) {
    Component best;
    Row order = {0, 1, 2};
    do {
        array<Row, 10> degree{};
        for (auto row : rows)
            for (int u = 0; u < 10; ++u)
                for (int j = 0; j < 3; ++j)
                    degree[u][j] += row[order[j]] >> u & 1;
        array<int, 10> p = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9};
        stable_sort(p.begin(), p.end(), [&](int u, int v) { return degree[u] < degree[v]; });
        vector<int> cut{0};
        for (int i = 1; i < 10; ++i)
            if (degree[p[i]] != degree[p[i-1]]) cut.push_back(i);
        cut.push_back(10);
        while (true) {
            array<int, 1024> image{};
            for (int j = 0; j < 10; ++j) image[1 << p[j]] = 1 << j;
            Component permuted;
            for (auto row : rows) {
                Row next{};
                for (int j = 0; j < 3; ++j)
                    for (int x : bits[row[order[j]]]) next[j] |= image[x];
                permuted.push_back(next);
            }
            sort(permuted.begin(), permuted.end());
            if (best.empty() || permuted < best) best = permuted;
            size_t j = 1;
            for (; j < cut.size(); ++j)
                if (next_permutation(p.begin()+cut[j-1], p.begin()+cut[j])) break;
            if (j == cut.size()) break;
        }
    } while (next_permutation(order.begin(), order.end()));
    return best;
}

struct State {
    // Four-set assignments, five-set domains, listed masks, and edge status.
    // Status 1 requires a row. Status 2 records its full data.
    array<uint8_t, 1024> assignment, domain, listed{}, status{}, high{};
    array<int, 120> edges{};
    array<int, 252> blocks{}, tests{};
    int m = 0, complete = 0, d = 0, test_count = 0, misses = 0;

    State() {
        assignment.fill(colors);
        domain.fill(colors | 1);
    }

    int mass() const { return m + 2*d + misses; }

    bool restrict_label(int face, int allowed) {
        if (domain[face] == 1) return allowed & 1;
        domain[face] &= allowed;
        if (domain[face] == 1) ++misses;
        else if (weight[domain[face]] == 1 && (domain[full ^ face] & domain[face])
                 && !restrict_label(full ^ face, 15 ^ domain[face])) return false;
        return domain[face] && mass() <= 89;
    }

    void require(int edge) {
        if (status[edge]) return;
        edges[m++] = edge;
        status[edge] = 1;
    }

    bool fix(int edge, int x, int i) {
        auto &t = assignment[edge | x];
        if (!(t & i)) return false;
        t = i;
        for (int y : bits[full ^ edge ^ x]) {
            int j = assignment[edge | y];
            if (weight[j] > 1) continue;
            int allowed = i == j ? (15 ^ i) : (colors ^ i ^ j);
            if (!restrict_label(edge | x | y, allowed)) return false;
        }
        return true;
    }

    bool record(int edge) {
        int group[16]{};
        for (int x : bits[full ^ edge]) {
            int i = assignment[edge | x];
            assert(weight[i] == 1);
            if (!fix(edge, x, i)) return false;
            group[i] |= x;
        }
        if (!group[2] || !group[4] || !group[8]) return false;
        int p = weight[group[2]]*weight[group[4]]*weight[group[8]];
        if (p > peak) return false;
        high[edge] = p == peak;
        for (int j = 0; j < m; ++j) {
            int other = edges[j];
            if (status[other] != 2 || weight[edge ^ other] != 2 ||
                !(high[edge] || high[other])) continue;
            int same = assignment[edge | other], count = 0;
            for (int v : bits[full ^ (edge | other)]) {
                int i = assignment[edge | v];
                if (i == assignment[other | v]) same |= i;
                else ++count;
            }
            if (same == colors && count > change) return false;
        }
        status[edge] = 2;
        ++complete;
        for (int x : bits[group[2]])
            for (int y : bits[group[4]])
                for (int z : bits[group[8]]) {
                    int k = edge | x | y | z;
                    if (listed[k]) continue;
                    blocks[d++] = k;
                    listed[k] = 1;
                    if (mass() > 89) return false;
                    for (int u : bits[k]) {
                        int face = k ^ u;
                        if (!listed[face]) {
                            tests[test_count++] = face;
                            listed[face] = 1;
                        }
                    }
                }
        return true;
    }

    // Every choice of three differently colored extensions at a block
    // pins three exterior assignments at the complementary edge.
    bool propagate() {
        for (int j = 0; j < d; ++j) {
            int k = blocks[j], group[16]{};
            for (int x : bits[k]) group[domain[k ^ x]] |= x;
            for (int x : bits[group[2]])
                for (int y : bits[group[4]])
                    for (int z : bits[group[8]]) {
                        int edge = k ^ x ^ y ^ z;
                        require(edge);
                        if (status[edge] == 2) continue;
                        if (!fix(edge, x, 2) || !fix(edge, y, 4) || !fix(edge, z, 8))
                            return false;
                    }
        }
        return mass() <= 89 && m <= 39;
    }

    void finish() const {
        int common = full;
        for (int j = 0; j < m; ++j) common &= edges[j];
        if (common) return;
        ++leaves;
        Component rows;
        array<int, 16> support{}, largest{};
        int changed = 0, initial = 0;
        for (int j = 0; j < m; ++j) {
            int edge = edges[j], group[16]{};
            for (int x : bits[full ^ edge]) group[assignment[edge | x]] |= x;
            rows.push_back({group[2], group[4], group[8]});
            int product = 1;
            for (int i : {2, 4, 8}) {
                support[i] |= group[i];
                largest[i] = max(largest[i], weight[group[i]]);
                product *= weight[group[i]];
            }
            assert(product == 5 || product == 8 || product == 9 || product == 12);
            initial += product == 5 ? -3086 : product == 8 ? 2674 : product == 9 ? 6514 : 12514;
        }
        if (initial <= -1496*m) return;
        for (int j = 0; j < d; ++j) {
            int k = blocks[j], group[16]{}, first = 0;
            for (int x : bits[k]) group[domain[k ^ x]] |= x;
            for (int x : bits[group[2]])
                for (int y : bits[group[4]])
                    for (int z : bits[group[8]]) {
                        int edge = k ^ x ^ y ^ z;
                        assert(status[edge] == 2);
                        if (!first) first = edge;
                        for (int v : bits[full ^ k]) {
                            int a = assignment[first | v], b = assignment[edge | v];
                            if (a != b) changed |= a | b;
                        }
                    }
        }
        for (int i : {2, 4, 8})
            if (!(changed & i) && (largest[i] >= 4 || weight[support[i]] >= largest[i]+2))
                return;
        ++kept;
        output.insert(canonical(rows));
    }

    void resolve(int edge, int pos) {
        auto &exterior = bits[full ^ edge];
        while (pos < 7 && weight[assignment[edge | exterior[pos]]] == 1) ++pos;
        if (pos == 7) {
            if (record(edge)) search();
            return;
        }
        int x = exterior[pos];
        for (int i : bits[assignment[edge | x]]) {
            State next = *this;
            if (next.fix(edge, x, i)) next.resolve(edge, pos+1);
        }
    }

    // Use only mandatory sites and the domains at this node.
    bool over_budget() const {
        int budget = 89 - mass();
        array<uint8_t, 1024> forbidden{}, booked{}, used{};
        // Two remaining points: count blocked triples and four-sets.
        for (int f : layer[5]) {
            int c = domain[f];
            if (c == 1 || weight[c] != 1) continue;
            for (int x : bits[f]) forbidden[f ^ x] |= c;
        }
        for (int q : layer[4]) {
            for (int x : bits[q]) booked[q ^ x] |= forbidden[q];
            if (listed[full ^ q]) used[q] = 1;
            else if (forbidden[q] == colors) {
                used[q] = 1;
                budget -= 2;
            }
        }
        for (int e : layer[3]) if (!status[e] && booked[e] == colors) --budget;
        if (budget < 0) return true;
        // A disjoint pair with the same singleton list costs two misses.
        for (int q : layer[4]) {
            if (used[q] || weight[forbidden[q]] != 2) continue;
            for (int p : disjoint[q])
                if (!used[p] && forbidden[q] == forbidden[p]) {
                    used[q] = used[p] = 1;
                    budget -= 2;
                    break;
                }
        }
        if (budget < 0) return true;
        // If neither projected opposite can be active, each representative
        // triple requires a miss on each of the two sides.
        for (int j = 0; j < d; ++j) {
            int k = blocks[j], b = full ^ k;
            int group[16]{}, possible = colors ^ forbidden[b];
            for (int x : bits[k]) {
                int i = domain[k ^ x];
                group[i] |= x;
                if (i == 1 || weight[i] != 1) continue;
                for (int l : bits[possible])
                    if (i != l && !(domain[b | x] & (colors ^ i ^ l))) possible ^= l;
            }
            if (possible) continue;
            for (int x : bits[group[2]])
                for (int y : bits[group[4]])
                    for (int z : bits[group[8]]) {
                        int e = k ^ x ^ y ^ z;
                        if (used[e | x] || used[e | y] || used[e | z]) continue;
                        used[e | x] = used[e | y] = used[e | z] = 1;
                        budget -= 2;
                    }
        }
        if (budget < 0) return true;
        // An unresolved label is either a miss itself, or forces a
        // fresh member via the other two colored extensions of a block.
        for (int pass = 2; pass <= 4; ++pass)
            for (int j = 0; j < test_count; ++j) {
                int f = tests[j], mask = domain[f];
                if (weight[mask] != pass) continue;
                int take[16]{};
                for (int u : bits[full ^ f]) {
                    int k = f | u;
                    if (!listed[k]) continue;
                    int reps[16]{};
                    for (int x : bits[f]) reps[domain[k ^ x]] |= x;
                    for (int i : bits[mask & colors]) if (!take[i]) {
                        int a = (i == 2 ? 4 : 2), b = colors ^ i ^ a;
                        for (int x : bits[reps[a]])
                            for (int y : bits[reps[b]]) {
                                int e = f ^ x ^ y;
                                if (booked[e] != colors && !status[e]) take[i] = e;
                            }
                    }
                }
                bool fresh = true;
                for (int i : bits[mask & colors]) if (!take[i]) fresh = false;
                if (!fresh) continue;
                for (int i : bits[mask & colors]) booked[take[i]] = colors;
                if (--budget < 0) return true;
            }
        return false;
    }

    void search() {
        ++nodes;
        if (!propagate() || over_budget()) return;
        if (m > complete) {
            int edge = 0, minimum = 10;
            for (int j = 0; j < m; ++j) {
                int e = edges[j];
                if (status[e] == 2) continue;
                int count = 0;
                for (int x : bits[full ^ e]) count += weight[assignment[e | x]] > 1;
                if (count < minimum) { edge = e; minimum = count; }
            }
            resolve(edge, 0);
            return;
        }
        int face = 0, minimum = 9;
        for (int j = 0; j < test_count; ++j) {
            int t = tests[j], size = weight[domain[t]];
            if (1 < size && size < minimum) { face = t; minimum = size; }
        }
        if (!face) { finish(); return; }
        for (int i : bits[domain[face]]) {
            State next = *this;
            if (next.restrict_label(face, i)) next.search();
        }
    }
};

// The exchange has color 2 in the mask notation.
// The common pair has mask 3 and the exchanged points have masks 4 and 8.
const array<pair<int,int>, 7> pairs{{
    {2,2}, {4,4}, {8,8}, {2,4}, {4,2}, {2,8}, {8,2}
}};

void start(int first, vector<int> row) {
    if (row.size() < 6) {
        for (int i = first; i < 7; ++i) {
            row.push_back(i);
            start(i, row);
            row.pop_back();
        }
        return;
    }
    if (row.back() <= 2 || !count(row.begin(), row.end(), 1)
                        || !count(row.begin(), row.end(), 2)) return;
    // Exchange ends, the two other colors, or both.
    for (auto perm : {array<int,7>{0,1,2,4,3,6,5},
                      array<int,7>{0,2,1,5,6,3,4},
                      array<int,7>{0,2,1,6,5,4,3}}) {
        auto other = row;
        for (int &v : other) v = perm[v];
        sort(other.begin(), other.end());
        if (other < row) return;
    }
    ++anchors;
    State st;
    st.require(7);
    st.require(11);
    if (!st.fix(7, 8, 2) || !st.fix(11, 4, 2)) return;
    for (int i = 0; i < 6; ++i) {
        auto [a,b] = pairs[row[i]];
        if (!st.fix(7, 16 << i, a) || !st.fix(11, 16 << i, b)) return;
    }
    peak = change = 0;
    for (int e : {7, 11}) {
        int g[16]{};
        for (int x : bits[full ^ e]) ++g[st.assignment[e | x]];
        peak = max(peak, g[2]*g[4]*g[8]);
    }
    for (int x : row) if (x > 2) ++change;
    if (peak <= 5) return;
    if (st.record(7) && st.record(11)) st.search();
    cerr << "start " << anchors << " product " << peak << " changes " << change
         << " nodes " << nodes << " canonical " << output.size() << '\n';
}

int main() {
    for (int i = 0; i < 1024; ++i) {
        for (int x = 1; x <= full; x <<= 1) if (i & x) bits[i].push_back(x);
        weight[i] = bits[i].size();
    }
    for (int j = 0; j <= full; ++j) layer[weight[j]].push_back(j);
    for (int u : layer[4])
        for (int v : layer[4])
            if (u < v && !(u & v)) disjoint[u].push_back(v);
    start(0, {});
    cerr << "anchors " << anchors << " nodes " << nodes << " leaves " << leaves
         << " kept " << kept << " canonical " << output.size() << '\n';
    for (auto &component : output) {
        cout << component.size();
        for (auto &row : component)
            for (int x : row) cout << ' ' << x;
        cout << '\n';
    }
}
