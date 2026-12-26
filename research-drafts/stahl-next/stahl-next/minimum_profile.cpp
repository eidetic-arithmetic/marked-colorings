// See Minimum-Profile.md. Compile as GNU C++17, with assertions.
#define LIMITED_RAINBOWS_LIBRARY
#include "limited_rainbows.cpp"
#include <string>
#include <bitset>
#include <memory>
// Any nonnegative integer edge prices give a rigorous bound.

constexpr int Q = 4 * N;
struct Price {
    struct Pair {
        int u, v;
    };
    vector<Pair> edges;
    int offset[N + 1], groups = 0, id[N][4], by[Q][4]{}, deg[Q]{};
    int fixed[4]{};
    int n = 0;
    Price(const Board &s) {
        // First combine connected components with the same pair of colors.
        int side[N]{}, q[N];
        for (int x = 0; x < N; ++x) {
            int a = s.list[x], d = weight(a);
            if (d == 1) {
                ++fixed[__builtin_ctz(a)];
                continue;
            }
            if (side[x]) continue;
            offset[groups++] = n;
            if (d > 2) {
                for (int b = a; b; b &= b - 1) {
                    int c = __builtin_ctz(b);
                    id[x][c] = n;
                    by[n++][c] = 1;
                }
                continue;
            }
            int c = __builtin_ctz(a), f = __builtin_ctz(a & (a - 1)), m = 1;
            q[0] = x;
            side[x] = 1;
            for (int k = 0; k < m; ++k) {
                int y = q[k], z = side[y] - 1;
                id[y][c] = n + z;
                id[y][f] = n + 1 - z;
                ++by[n + z][c];
                ++by[n + 1 - z][f];
                for (int w : neighbors[y])
                    if (s.list[w] == a) {
                        assert(side[w] != side[y]);
                        if (!side[w]) {
                            side[w] = 3 - side[y];
                            q[m++] = w;
                        }
                    }
            }
            n += 2;
        }
        offset[groups] = n;
        edges.reserve(4500);
        for (int x = 0; x < N; ++x)
            if (weight(s.list[x]) > 1)
                for (int y : neighbors[x])
                    if (y < x && weight(s.list[y]) > 1) {
                        if (s.list[x] == s.list[y] && weight(s.list[x]) == 2) continue;
                        for (int a = s.list[x] & s.list[y]; a; a &= a - 1) {
                            int j = __builtin_ctz(a), u = id[x][j], v = id[y][j];
                            ++deg[u];
                            ++deg[v];
                            edges.push_back({u, v});
                        }
                    }
    }

    // One price for each mutually exclusive pair of choices. A valid
    // orientation pays it at most once. Rounding always precedes use.
    static constexpr int scale = 65536;
    long long exact(int c, const vector<float> &w) const {
        long long cost[Q];
        long long lower = fixed[c] * scale;
        for (int i = 0; i < n; ++i) cost[i] = by[i][c] * scale;
        for (int j = 0; j < int(edges.size()); ++j) {
            int t = 0;
            if (w[j] > 0 && w[j] < 8192) t = int(w[j] * scale + 0.5f);
            auto [u, v] = edges[j];
            cost[u] += t;
            cost[v] += t;
            lower -= t;
        }
        for (int i = 0; i < groups; ++i)
            lower += *min_element(cost + offset[i], cost + offset[i + 1]);
        return lower;
    }
    // Choose prices by a projected primal-dual iteration. The exact bound above
    // alone decides whether to prune. Rounding or failed convergence costs time only.
    int score(int c, int rounds, float rate = .25f) const {
        float hist[Q], x[Q], cost[Q], grad[Q], step[N];
        for (int g = 0; g < groups; g++) {
            int a = offset[g], b = offset[g + 1], d = 1, lo = N + 1, m = 0;
            for (int i = a; i < b; ++i) {
                d = max(d, deg[i]);
                lo = min(by[i][c], lo);
            }
            for (int i = a; i < b; ++i)
                if (by[i][c] == lo) ++m;
            for (int i = a; i < b; ++i) {
                cost[i] = by[i][c];
                hist[i] = x[i] = by[i][c] == lo ? 1.f / m : 0.f;
            }
            step[g] = .49f / (d * rate);
        }
        vector<float> w(edges.size());
        int best = 0;
        for (int it = 1; it <= rounds; ++it) {
            copy_n(cost, n, grad);
            for (int j = 0; j < int(edges.size()); j++) {
                auto [u, v] = edges[j];
                float p = w[j] = max(0.f, w[j] + rate * (hist[u] + hist[v] - 1.f));
                grad[u] += p;
                grad[v] += p;
            }
            if (it % 8 == 0 || it == rounds) {
                long long lower = exact(c, w);
                best = max(best, int((lower + scale - 1) / scale));
                if (best >= 90) return it;
            }
            for (int g = 0; g < groups; g++) {
                int a = offset[g], b = offset[g + 1];
                if (b == a + 2) {
                    float p =
                        min(1.f, max(0.f, x[a] + (grad[a + 1] - grad[a]) * (.5f * step[g])));
                    hist[a] = 2 * p - x[a];
                    hist[a + 1] = 1 - hist[a];
                    x[a] = p;
                    x[a + 1] = 1.f - p;
                } else {
                    float y[4], z = -1;
                    for (int i = a; i < b; i++) z += (y[i - a] = x[i] - step[g] * grad[i]);
                    int m = b - a;
                    z /= m;
                    while (true) {
                        float sum = -1;
                        int q = 0;
                        for (int i = a; i < b; ++i)
                            if (y[i - a] > z) {
                                sum += y[i - a];
                                ++q;
                            }
                        if (q >= m || q == 0) break;
                        m = q;
                        z = sum / m;
                    }
                    for (int i = a; i < b; i++) {
                        float p = max(0.f, y[i - a] - z);
                        hist[i] = 2 * p - x[i];
                        x[i] = p;
                    }
                }
            }
        }
        return -best;
    }
};
struct Wide : Test {
    Wide(Four p) : Test(p) {}
    long long lp = 0, priced = 0;
    int deep = 0;

    // Use the lexicographically LEAST profile in the selected component.
    // A violation by partial multiplicities persists under completion.
    bool fits(Four f) const {
        if (!f[0] || !f[1] || !f[2] || !f[3]) return true;
        int two = 0, three = 0;
        for (int i : f) {
            two += i >= 2;
            three += i >= 3;
        }
        if (profile[2] == 2) return two != 4;
        return two <= 2 && (profile[0] != 4 || three <= 1);
    }

    // In the 3221 test no balanced member can appear anywhere.
    bool scan_all(Board &s) const {
        bool changed = true;
        while (changed) {
            changed = false;
            for (auto &e : extensions) {
                Four f{};
                int seen = 0, known = 0;
                for (int i : e)
                    if (weight(s.list[i]) == 1) {
                        ++f[__builtin_ctz(s.list[i])];
                        seen |= s.list[i];
                        ++known;
                    }
                if (weight(seen) < 3 || known < 7) continue;
                if (!fits(f)) return false;
                for (int i : e)
                    if (weight(s.list[i]) > 1) {
                        int m = s.list[i];
                        for (int b = m; b; b &= b - 1) {
                            int c = __builtin_ctz(b);
                            ++f[c];
                            if (!fits(f)) m ^= 1 << c;
                            --f[c];
                        }
                        if (m == s.list[i]) continue;
                        if (!m) return false;
                        changed = true;
                        if (weight(m) == 1) {
                            if (!s.force(i, m)) return false;
                        } else
                            s.list[i] = m;
                    }
            }
        }
        return true;
    }

    // Start at 0123. Use profile restrictions only inside its component.
    // A completely specified bipartite component cannot contain our anchor.
    static int four_id[4096], exterior[495], point[495][8];
    static void setup_fours() {
        int j = 0;
        for (int a = 0; a <= all; ++a)
            if (weight(a) == 4) {
                four_id[a] = j;
                exterior[j] = all ^ a;
                for (int k = 0; k < 8; ++k) point[j][k] = sites[extensions[j][k]] ^ a;
                ++j;
            }
        assert(j == 495 && four_id[15] == 0);
    }

    bool scan_component(Board &s) const {
        bool changed;
        do {
            changed = false;
            bool complete = true, bipartite = true;
            int q[495], side[495]{}, end = 1;
            q[0] = 0;
            side[0] = 1;
            for (int h = 0; h < end; ++h) {
                int a = q[h], p[4][8];
                Four f{};
                for (int j = 0; j < 8; ++j) {
                    int v = s.list[extensions[a][j]];
                    if (weight(v) == 1) {
                        int c = __builtin_ctz(v);
                        p[c][f[c]++] = point[a][j];
                    } else
                        complete = false;
                }
                assert(f[0] && f[1] && f[2] && f[3]);
                if (!fits(f)) return false;
                for (int i : extensions[a])
                    if (weight(s.list[i]) > 1) {
                        int m = s.list[i];
                        for (int b = m; b; b &= b - 1) {
                            int c = __builtin_ctz(b);
                            ++f[c];
                            if (!fits(f)) m ^= 1 << c;
                            --f[c];
                        }
                        if (m == s.list[i]) continue;
                        if (!m) return false;
                        changed = true;
                        if (weight(m) == 1) {
                            if (!s.force(i, m)) return false;
                        } else
                            s.list[i] = m;
                    }
                for (int i = 0; i < f[0]; ++i)
                    for (int j = 0; j < f[1]; ++j)
                        for (int k = 0; k < f[2]; ++k)
                            for (int l = 0; l < f[3]; ++l) {
                                int b = four_id[exterior[a] ^ p[0][i] ^ p[1][j] ^ p[2][k] ^
                                                p[3][l]];
                                if (side[b] == side[a]) bipartite = false;
                                if (!side[b]) {
                                    side[b] = 3 - side[a];
                                    q[end++] = b;
                                }
                            }
            }
            if (complete && bipartite) return false;
        } while (changed);
        return true;
    }

    // A set bit in want means that color still needs a proof.
    // If all else fails, split with no cutoff on a single site.
    void finish(Board &s, int want, int dep) {
        ++calls;
        deep = max(deep, dep);
        if (calls % 200000 == 0) {
            cerr << "calls " << calls << " ";
            for (int k : selected) cerr << k << " ";
            cerr << endl;
        }
        if (profile[2] == 2 ? !scan_all(s) : !scan_component(s)) return;
        Four l{};
        if (!s.count(l)) return;
        for (int j = 0; j < 4; ++j)
            if (l[j] >= 90) want &= ~(1 << j);
        if (!want) return;
        if (dep % 2 == 0) {
            auto p = make_unique<Price>(s);
            ++lp;
            for (int j = 0; j < 4; ++j)
                if (want >> j & 1) {
                    int t = p->score(j, dep ? 64 : 128);
                    if (t > 0) {
                        ++priced;
                        want ^= 1 << j;
                    } else
                        l[j] = max(l[j], -t);
                }
            if (!want) return;
        }
        int a = -1;
        for (int j = 0; j < 4; ++j)
            if ((want >> j & 1) && (a < 0 || l[j] < l[a])) a = j;
        assert(a >= 0);
        int i = s.branch(a);
        for (int b = s.list[i]; b; b &= b - 1) {
            Board child = s;
            if (child.force(i, b & -b)) finish(child, want, dep + 1);
        }
    }

    using Pool = bitset<1300>;
    Pool domain[16][16];
    // At each opposite four-set, the four exterior representatives
    // have fixed colors. The other four extensions form one column.
    void visit(const Board &s, int d, int start) {
        ++prefixes[d];
        if (d == 1)
            cerr << "First word " << prefixes[d] << " " << selected[0] << " full "
                 << prefixes[4] << " nodes " << calls << " priced " << lp << " depth " << deep
                 << endl;
        if (d == 4) {
            long long old = calls;
            if (prefixes[d] % 100000 == 0)
                cerr << "Full " << prefixes[d] << " calls " << calls << endl;
            Board child = s;
            finish(child, 15, 0);
            largest = max(largest, calls - old);
            return;
        }
        Pool pool;
        pool.set();
        for (int v = 0; v < int(opposite.size()); ++v) {
            Four f{1, 1, 1, 1};
            int b = opposite[v];
            for (int k = 0; k < 4; ++k) {
                int m = s.list[index_of[b | (1 << k)]];
                if (weight(m) == 1) ++f[__builtin_ctz(m)];
            }
            if (!fits(f)) return;
            int m = s.list[index_of[b | (1 << d)]];
            if (weight(m) > 1)
                for (int a = m; a; a &= a - 1) {
                    int c = __builtin_ctz(a);
                    ++f[c];
                    if (!fits(f)) m ^= 1 << c;
                    --f[c];
                }
            pool &= domain[v][m];
            if (pool.none()) return;
        }
        for (int i = pool._Find_first(); i < int(words.size()); i = pool._Find_next(i)) {
            if (i < start) continue;
            selected[d] = i;
            if (least[i] < selected[0]) continue;
            Board child = s;
            bool ok = true;
            for (int v = 0; v < int(opposite.size()); ++v) {
                int i0 = index_of[opposite[v] | (1 << d)];
                if (!child.force(i0, 1 << words[i][v])) {
                    ok = false;
                    break;
                }
            }
            if (ok && canonical(d + 1)) visit(child, d + 1, i);
        }
    }
    void verify() {
        Board s;
        int bit = 16;
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < profile[i]; ++j) {
                parts[i].push_back(bit);
                assert(s.force(index_of[15 | bit], 1 << i));
                bit *= 2;
            }
        for (int a : parts[0])
            for (int b : parts[1])
                for (int c : parts[2])
                    for (int d : parts[3]) {
                        representatives.push_back({a, b, c, d});
                        transversals.push_back(a + b + c + d);
                        opposite.push_back(all - 15 - a - b - c - d);
                    }
        generate(0, {});
        symmetries();
        assert(words.size() <= Pool().size());
        for (int i = 0; i < int(words.size()); ++i)
            for (int v = 0; v < int(opposite.size()); ++v)
                for (int m = 1; m < 16; ++m)
                    if (m >> words[i][v] & 1) domain[v][m].set(i);
        visit(s, 0, 0);
        for (int k : profile) cout << k;
        cout << " words " << words.size() << " symmetries " << group.size() << " prefixes";
        for (long long k : prefixes) cout << " " << k;
        cout << " calls " << calls << " largest " << largest << " depth " << deep
             << " boards priced " << lp << " colors proved by prices " << priced << endl;
    }
};
int Wide::four_id[4096], Wide::exterior[495], Wide::point[495][8];
#ifndef MINIMUM_PROFILE_LIBRARY
int main(int argc, char **argv) {
    build_sites();
    Wide::setup_fours();
    assert(argc == 1 || argc == 2);
    string s = argc == 1 ? "all" : argv[1];
    assert(s == "all" || s == "3221" || s == "3311" || s == "4211");
    if (s == "all" || s == "3221") Wide({3, 2, 2, 1}).verify();
    if (s == "all" || s == "3311") Wide({3, 3, 1, 1}).verify();
    if (s == "all" || s == "4211") Wide({4, 2, 1, 1}).verify();
}
#endif
