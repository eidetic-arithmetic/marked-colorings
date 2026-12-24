// Retained pairs, obligatory exceptions and the extra memberships still
// needed after paying them. See two-loss.md.
#ifdef NDEBUG
#error "The proof requires assertions"
#endif
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;

template<size_t M> struct Graph {
    using Set = bitset<M>;
    array<Set, M> edge{};
    long long calls = 0;
    bool cover(Set r, int budget) {
        ++calls;
        if (budget < 0) return false;
        Set unused = r;
        int high = 0, v = 0, left = budget;
        for (auto i = r._Find_first(); i < M; i = r._Find_next(i)) {
            int d = (r & edge[i]).count();
            if (d > high) high = d, v = i;
            if (!unused[i]) continue;
            auto j = (unused & edge[i])._Find_first();
            if (j == M) continue;
            if (--left < 0) return false;
            unused.reset(i).reset(j);
        }
        if (high <= 1) return true;
        r.reset(v);
        return cover(r & ~edge[v], budget-high) || cover(r, budget-1);
    }
};

template<int M> struct Search {
    static constexpr int V = M*(M-1)*(M-2)*(M-3)/24;
    static constexpr int A = (M-1)*(M-2)*(M-3)/6;
    static constexpr int H = A - (M-5)*(M-6)*(M-7)/6 + 1;
    static constexpr int K = 3*(M-3)*(M-4)/2 + M-3;
    using Family = bitset<V>;
    using Row = array<Family, 3>;
    struct Shape {
        int center, leaves, cost, roles, needed, split;
        Family forced;
        bool has(int s) const {
            return center ? (s & center) && (s & leaves) : __builtin_popcount(s & leaves) >= 2;
        }
    };
    struct Choice {
        const Shape *shape;
        Family required, forced;
    };
    vector<Shape> shapes;
    vector<Choice> choices;
    int site[V], index[1 << M]{}, z, j, e[2], k;
    int path[10]{}, count = 0, complete = 0, joint = 0;
    long long nodes[10]{};
    Graph<V> disjoint;
    Graph<320> conflict;

    Search() {
        int v = 0;
        for (int s = 0; s < (1 << M); ++s) if (__builtin_popcount(s) == 4) {
            index[s] = v;
            site[v++] = s;
        }
        assert(v == V);
        for (int i = 0; i < V; ++i) for (int h = 0; h < V; ++h)
            if (!(site[i] & site[h])) disjoint.edge[i].set(h);
        const int cost[] = {K-(13*M-69), K-((M-2)*(M-3)/2+9*M-52), (M-7)*(M-8)/2, 0};
        for (int t = 3; t >= 0; --t) {
            for (int b = 0; b < (1 << M); ++b) if (__builtin_popcount(b) == t) {
                for (int i = 0; i <= M; ++i) {
                    int c = i == M ? 0 : 1 << i;
                    if ((b & c) || (t == 0 && c) || ((t == 1 || t == 2) && !c)
                        || (t == 1 && c > b)) continue;
                    Shape a{c, b, cost[t], t == 3 ? c : 0, 0, 0, {}};
                    auto role = [=](int x) { return 2*((c >> x) & 1) + ((b >> x) & 1); };
                    for (int x = 1; x < M; ++x) {
                        if (role(x) > role(x-1)) a.needed |= 1 << x;
                        if (role(x) != role(x-1)) a.split |= 1 << x;
                    }
                    for (int h = 0; h < V; ++h) if (a.has(site[h])) a.forced.set(h);
                    shapes.push_back(a);
                }
            }
        }
    }

    void finish(int budget, const Row &r) {
        ++complete;
        assert(M == 11);
        int target = -budget, sites[320], len = 0;
        bitset<320> all;
        for (int i = k; i > 0; --i) {
            auto &a = choices[path[i]];
            int want = K-a.shape->cost-int(a.forced.count());
            if (!want) continue;
            Family p = r[0] & ~a.forced;
            for (auto v = a.forced._Find_first(); v < V; v = a.forced._Find_next(v))
                p &= ~disjoint.edge[v];
            int avail = p.count(), spent = max(0, want-avail);
            while (spent <= budget && !disjoint.cover(p, avail-want+spent)) ++spent;
            if (spent > budget) return;
            budget -= spent;
            target += want;
        }
        ++joint;
        for (int i = k; i > 0; --i) {
            auto &a = choices[path[i]];
            if (K-a.shape->cost == int(a.forced.count())) continue;
            Family p = r[0] & ~a.forced;
            for (auto v = a.forced._Find_first(); v < V; v = a.forced._Find_next(v))
                p &= ~disjoint.edge[v];
            int first = len;
            for (auto v = p._Find_first(); v < V; v = p._Find_next(v)) {
                assert(len < 320);
                sites[len] = v;
                all.set(len);
                conflict.edge[len].reset();
                for (int h = 0; h < len; ++h) {
                    if (h >= first ? disjoint.edge[v][sites[h]]
                                   : int(v) == sites[h] && !r[1][v]) {
                        conflict.edge[len].set(h);
                        conflict.edge[h].set(len);
                    }
                }
                ++len;
            }
        }
        assert(!conflict.cover(all, len-target));
    }

    void go(int left, int budget, int cuts, const Row &r, const vector<int> &candidates,
            int full, int once) {
        ++nodes[left];
        if (!left) {
            finish(budget, r);
            return;
        }
        vector<int> available;
        for (int i : candidates) {
            const Choice &a = choices[i];
            const Shape &b = *a.shape;
            if ((b.roles & full) || b.cost > budget || (a.required & ~r[0]).any()) continue;
            if (b.cost+int((a.forced & ~r[0]).count()) <= budget) available.push_back(i);
        }
        for (int i : available) {
            const auto &a = choices[i];
            const auto &b = *a.shape;
            if (b.cost*left > budget || (b.needed & ~cuts)) continue;
            const Family &f = a.forced;
            int price = b.cost + (f & ~r[0]).count();
            if (price*left > budget) continue;
            path[left] = i;
            Row next{(r[0] & ~f) | r[1], (r[1] & ~f) | r[2], r[2] & ~f};
            int used = full | (b.roles & ~((1 << z)-1));
            if (z == 2) used |= b.roles & once;
            go(left-1, budget-price, cuts | b.split, next, available, used, once | b.roles);
        }
    }

    int demand(int s) const { return 1 + (z == 1 ? 2*(s & 1) : __builtin_popcount(s & 3)); }

    void solve(int slack) {
        ++count;
        k = M-5-j;
        assert(slack == k*K+j*H-V-2*A+42-M);
        Row r;
        int cuts = 0;
        for (int i = 1; i < M; ++i) {
            if (i <= z) cuts |= 1 << i;
            for (int h = 0; h < j; ++h)
                if (((e[h] >> i) & 1) != ((e[h] >> (i-1)) & 1)) cuts |= 1 << i;
        }
        for (int v = 0; v < V; ++v) {
            int s = site[v], d = demand(s);
            for (int i = 0; i < j; ++i)
                if ((s & (e[i] | (1 << i))) == s) d = min(d, demand(e[i]));
            for (int i = 0; i < j; ++i)
                if (s == e[i] || ((s >> i & 1) && (s & e[i]))) --d;
            assert(0 <= d && d <= 3);
            for (int a = 0; a < d; ++a) r[a].set(v);
        }
        choices.clear();
        vector<int> possible;
        for (const auto &b : shapes) {
            Family req;
            bool valid = true;
            for (int i = 0; i < j; ++i) if (b.has(e[i] | (1 << i))) {
                if (b.has(~e[i])) valid = false;
                req.set(index[e[i]]);
            }
            Family f = req | b.forced;
            if (valid && b.cost <= slack && int(f.count()) <= K-b.cost) {
                possible.push_back(choices.size());
                choices.push_back({&b, req, f});
            }
        }
        go(k, slack, cuts, r, possible, 0, (1 << j)-1);
    }

    void run(const char *file, int expected) {
        ifstream in(file);
        int slack;
        while (in >> z >> j >> slack) {
            assert(1 <= z && z <= 2 && 0 <= j && j <= z);
            for (int h = 0; h < j; ++h) in >> e[h];
            assert(in);
            if (M == 10 && j) continue;
            solve(slack);
        }
        assert(in.eof() && count == expected);
        cout << M << " points, " << count << " cases, prefixes by number still needed";
        for (int i = 0; i <= M-5; ++i) cout << " " << nodes[i];
        cout << ", complete " << complete << ", joint tests " << joint
             << ", VC nodes " << disjoint.calls << " / " << conflict.calls << endl;
    }
};

int main(int argc, char **argv) {
    assert(argc == 5);
    Search<10>().run(argv[1], 2);
    Search<11>().run(argv[2], 15);
    Search<12>().run(argv[3], 15);
    Search<13>().run(argv[4], 13);
}
