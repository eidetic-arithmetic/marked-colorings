// Transversal pairs after removing ordinary centers. See three-loss.md.
#ifdef NDEBUG
#error "The checks require assertions"
#endif
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;

template<int M> struct Search {
    static constexpr int V = M*(M-1)*(M-2)*(M-3)/24;
    static constexpr int A = (M-1)*(M-2)*(M-3)/6;
    static constexpr int H = A - (M-5)*(M-6)*(M-7)/6 + 1;
    static constexpr int K = 3*(M-3)*(M-4)/2 + M-3;
    using Family = bitset<V>;
    using Row = array<Family, 4>;
    struct Shape {
        int center, triple; // masks. A zero center denotes a triangle.
        Family forced;
        vector<Family> extra;

        bool has_pair(int s) const {
            return center ? (s & center) && (s & triple) :
                __builtin_popcount(s & triple) >= 2;
        }
    };
    int site[V];
    vector<Shape> shapes;
    struct Choice {
        const Shape *shape;
        Family forced; // includes the required HM exceptions
        Family required;
    };
    vector<Choice> choices;
    int j, k, slack, gap, weight[3], center[3], exception[3], chosen[8];
    long long nodes[8]{}, endings = 0, tests = 0;

    Search() {
        int v = 0;
        for (int i = 0; i < 1 << M; ++i)
            if (__builtin_popcount(i) == 4) site[v++] = i;
        assert(v == V);
        for (int b = 0; b < 1 << M; ++b) if (__builtin_popcount(b) == 3) {
            for (int i = 0; i <= M; ++i) {
                int c = (i == M ? 0 : 1 << i);
                if (c & b) continue;
                Shape a{c, b, {}, {}};
                for (int t = 0; t < V; ++t) if (a.has_pair(site[t])) a.forced.set(t);
                assert(int(a.forced.count()) == K - (c ? M-4 : 0));
                if constexpr (M == 10) {
                    if (!c) a.extra.push_back({});
                    else for (int u = 0; u < 1 << M; ++u) {
                        int l = __builtin_popcount(u);
                        if ((u & (c | b)) || (l != 2 && l != 3 && l != M-4)) continue;
                        Family f;
                        for (int t = 0; t < V; ++t) {
                            int s = site[t];
                            if (s & c ? !(s & b) && (s & u) == u :
                                        (s & b) == b && (s & u)) f.set(t);
                        }
                        assert(int((f | a.forced).count()) == K - (l == 3 ? M-8 : 0));
                        a.extra.push_back(f);
                    }
                }
                shapes.push_back(move(a));
            }
        }
    }

    static Row pay(const Row &r, const Family &f) {
        return {(r[0] & ~f) | r[1], (r[1] & ~f) | r[2],
                (r[2] & ~f) | r[3], r[3] & ~f};
    }

    // An arbitrary last color misses at least one endpoint per matched edge.
    bool last(Family f, int need) {
        ++tests;
        int upper = f.count();
        for (int a = 0; a < V; ++a) if (f[a])
            for (int b = a+1; b < V; ++b) if (f[b] && !(site[a] & site[b])) {
                f.reset(b);
                --upper;
                break;
            }
        return upper >= need;
    }

    // At ten alone some entire lists of forced members fit. Complete them.
    bool finish(int i, int budget, const Row &r) {
        if (i > chosen[0]) return chosen[0] == k || last(r[0], K-gap-budget);
        const Choice &a = choices[chosen[i]];
        for (const Family &e : a.shape->extra) {
            if ((a.required & ~(a.shape->forced | e)).any()) continue;
            Family f = e & ~a.forced;
            int cost = K - int(a.forced.count()) - int((f & r[0]).count());
            assert(cost >= 0);
            if (cost <= budget && finish(i+1, budget-cost, pay(r, f))) return true;
        }
        return false;
    }

    // Equal labels permit arbitrary permutations within each consecutive run.
    using Labels = array<int, M>;
    static int role(const Shape &a, int i) {
        return 2*((a.center >> i) & 1) + ((a.triple >> i) & 1);
    }

    bool search(int left, int budget, const Labels &g, const Row &r,
                const vector<int> &candidates) {
        ++nodes[left];
        if (!left) {
            ++endings;
            if constexpr (M == 10) return finish(1, budget, r);
            return true;
        }
        vector<int> possible;
        for (int t : candidates) {
            const Choice &a = choices[t];
            if ((a.required & ~r[0]).any()) continue;
            if (int((a.forced & ~r[0]).count()) <= budget) possible.push_back(t);
        }
        for (int t : possible) {
            const Choice &a = choices[t];
            int cost = (a.forced & ~r[0]).count();
            if (left * cost > budget) continue;
            Labels h;
            bool ordered = true;
            for (int i = 0; i < M; ++i) {
                h[i] = g[i]*3 + role(*a.shape, i);
                if (i && g[i-1] == g[i] && h[i-1] < h[i]) ordered = false;
            }
            if (!ordered) continue;
            chosen[left] = t;
            if (search(left-1, budget-cost, h, pay(r, a.forced), possible)) return true;
        }
        return false;
    }

    int demand(int s) const {
        int d = 1;
        for (int i = 0; i < 3; ++i) if (s >> i & 1) d += weight[i];
        return d;
    }

    bool solve() {
        k = M-4-j;
        assert(3 <= k && k <= 7 && 0 <= slack && slack < 2*gap);
        assert(slack == k*K + j*H - V - 3*A + std::max(29, 41-M));
        int block[3];
        for (int i = 0; i < j; ++i) block[i] = exception[i] | (1 << center[i]);
        Row r{};
        for (int t = 0; t < V; ++t) {
            int s = site[t], d = demand(s);
            for (int i = 0; i < j; ++i) if ((s & block[i]) == s)
                d = min(d, demand(exception[i]));
            for (int i = 0; i < j; ++i)
                if (s == exception[i] || (s >> center[i] & 1 && s & exception[i])) --d;
            assert(0 <= d && d <= 4);
            for (int q = 0; q < d; ++q) r[q].set(t);
        }
        Labels g{};
        for (int v = 0; v < M; ++v) {
            if (v < 3 && weight[v]) g[v] = 8 + v;
            else for (int i = 0; i < j; ++i)
                if (exception[i] >> v & 1) g[v] |= 1 << i;
        }
        choices.clear();
        vector<int> candidates;
        for (const Shape &a : shapes) {
            Family required;
            bool compatible = true;
            for (int i = 0; i < j; ++i) if (a.has_pair(block[i])) {
                int e = exception[i];
                if (a.has_pair(~e)) compatible = false;
                required.set(lower_bound(site, site+V, e) - site);
            }
            if (!compatible || (required & ~r[0]).any()) continue;
            Family f = a.forced | required;
            if (int((f & ~r[0]).count()) > slack) continue;
            candidates.push_back(choices.size());
            choices.push_back({&a, f, required});
        }
        for (int omit = 0; omit <= 1 && omit*gap <= slack; ++omit) {
            chosen[0] = k-omit;
            if (search(k-omit, slack-omit*gap, g, r, candidates)) return true;
        }
        return false;
    }

    void run(const char *path, int expected) {
        ifstream in(path);
        int m, count = 0;
        while (in >> m >> j >> slack >> gap) {
            assert(j == 2 || j == 3);
            for (int &i : weight) in >> i;
            for (int i = 0; i < j; ++i) in >> center[i];
            for (int i = 0; i < j; ++i) in >> exception[i];
            assert(in);
            if (m != M) continue;
            ++count;
            assert(!solve());
        }
        assert(in.eof() && count == expected);
        cout << M << " points, " << count << " configurations, nodes";
        for (int i = 7; i >= 1; --i) cout << ' ' << nodes[i];
        cout << ", complete lists " << endings << ", last-color tests " << tests << endl;
    }
};

int main(int argc, char **argv) {
    assert(argc == 2);
    Search<10>().run(argv[1], 251);
    Search<11>().run(argv[1], 352);
    Search<12>().run(argv[1], 378);
    Search<13>().run(argv[1], 343);
    Search<14>().run(argv[1], 346);
}
