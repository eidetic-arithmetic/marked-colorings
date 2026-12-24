// Restore one ordinary center to ten retained points. See return-ten.md.
#include "regular.hpp"
#include "two_colors.hpp"

constexpr int y = 1 << 10;
vector<Type> types;
vector<Shape> shapes;

void unmarked(bool internal) {
    const int e = internal ? 15 : 7;
    const int loss = internal ? 28 : 32;
    Family base;
    for (int i = 0; i < V; ++i) {
        int s = points[i];
        if ((s & y) ? !(s & e) : s != e) base.set(i);
    }
    int quota = (int(base.count()) - loss + 2)/3;
    assert(quota == (internal ? 67 : 71));
    Cells groups(3);
    for (int x = 0; x < N; ++x)
        groups[(e >> x & 1) ? 0 : x == 10 ? 2 : 1].push_back(x);
    vector<Family> masks;
    if (internal) {
        for (int w = 0; w < y; ++w) if (!(w & e) && __builtin_popcount(w) == 4) {
            Family hit;
            for (int i = 0; i < V; ++i) if (w & points[i]) hit.set(i);
            masks.push_back(hit);
        }
        assert(masks.size() == 15);
    } else masks.push_back(base);

    TwoColors<192> test;
    using Set = bitset<192>;
    int graphs = 0, survivors = 0;
    auto visit = [&](const Family &f) {
        vector<Family> checked;
        for (const Family &hit : masks) {
            Family r = base & ~(f & hit);
            if (int((base ^ r).count()) < quota) continue;
            if (find(checked.begin(), checked.end(), r) != checked.end()) continue;
            checked.push_back(r);
            ++graphs;
            int n = 0, site[192];
            Set all;
            for (auto i = r._Find_first(); i < V; i = r._Find_next(i)) {
                assert(n < 192);
                all.set(n);
                site[n] = i;
                test.adj[n].reset();
                for (int j = 0; j < n; ++j) if (disjoint[i][site[j]]) {
                    test.adj[n].set(j);
                    test.adj[j].set(n);
                }
                ++n;
            }
            if (!test.possible({}, {}, all, loss)) continue;
            ++survivors;
            assert(internal);
            for (size_t a = 0; a < masks.size(); ++a) for (size_t b = 0; b <= a; ++b) {
                Set first, second, either;
                int budget = loss;
                for (int i = 0; i < n; ++i) {
                    if (masks[a][site[i]]) {
                        if (masks[b][site[i]]) either.set(i);
                        else first.set(i);
                    } else if (masks[b][site[i]]) second.set(i);
                    else --budget;
                }
                assert(!test.possible(first, second, either, budget));
            }
        }
    };
    place_regular(shapes, quota, 92, base, groups, visit);
    cout << "Unmarked, internal " << internal << ", graphs " << graphs
         << ", before witness test " << survivors << ", nodes " << test.calls << endl;
}

struct Marked {
    int k;
    bool internal;
    Family prior[5];
    int gain[5], tie_score[5];
    uint64_t nodes[5]{}, tests = 0, survivors = 0;

    void search(int left, int need, const Row &r, const Cells &groups) {
        ++nodes[left];
        if (left == 1) {
            // When all exceptions are internal no deleted color can pay at y.
            Family forbidden;
            if (internal) {
                if ((r[1] & star[10]).any()) return;
                Family must = r[0] & star[10];
                for (auto i = must._Find_first(); i < V; i = must._Find_next(i))
                    forbidden |= disjoint[i];
                if ((forbidden & must).any()) return;
            }
            Family eligible = r[0] & ~forbidden;
            if (int(eligible.count()) < need) return;
            ++tests;
            if (!one_color(eligible, int(eligible.count()) - need)) return;
            ++survivors;
        }
        int quota = (need+left-1)/left;
        assert(quota >= 67);
        prior[left] = r[0];
        auto visit = [&](const Family &f) {
            for (int i = left+1; i <= k; ++i) {
                Family paid = f & prior[i];
                int score = paid.count();
                if (score > gain[i] ||
                    (score == gain[i] && int((paid & ~star[0]).count()) > tie_score[i])) return;
            }
            if (left == 1) {
                assert(internal && (r[0] & star[10] & ~f).any());
                return;
            }
            gain[left] = (f & r[0]).count();
            tie_score[left] = (f & r[0] & ~star[0]).count();
            search(left-1, need-gain[left], pay(r, f), refine(groups, f));
        };
        place_regular(shapes, quota, 92, r[0], groups, visit);
    }

    void solve(int e, int a) {
        k = a ? 3 : 4;
        internal = __builtin_popcount(e) == 4;
        int loss = internal ? 28 : 32;
        Row r;
        Cells groups;
        for (int x = 0; x < N; ++x) {
            auto match = [&](const vector<int> &cell) {
                int b = cell.front();
                return x != 0 && x != 10 && b != 0 && b != 10
                    && (e >> x & 1) == (e >> b & 1) && (a >> x & 1) == (a >> b & 1);
            };
            auto it = find_if(groups.begin(), groups.end(), match);
            if (it == groups.end()) groups.push_back({x});
            else it->push_back(x);
        }
        for (int i = 0; i < V; ++i) {
            int s = points[i], d = 1 + (s & 1);
            if (a && (s & (a | 1)) == s && d == 2) --loss, --d;
            if (s == e || ((s & y) && (s & e))) --d;
            if (a && (s == a || ((s & 1) && (s & a)))) --d;
            assert(d >= 0);
            for (int j = 0; j < d; ++j) r[j].set(i);
        }
        int need = mass(r)-loss;
        assert(need == (internal ? 321 : 333) - (a ? 101 : 0));
        search(k, need, r, groups);
    }
};

void marked(bool internal, bool marked_center) {
    Marked check{};
    int cases = 0;
    for (int e : {7, 14, 15, 30}) {
        if ((__builtin_popcount(e) == 4) != internal) continue;
        if (!marked_center) {
            check.solve(e, 0);
            ++cases;
            continue;
        }
        bool seen[5]{};
        for (int a = 2; a < y; a += 2) if (__builtin_popcount(a) == 4) {
            int h = __builtin_popcount(e & a);
            if (seen[h]) continue;
            seen[h] = true;
            if (internal && (e == a || ((e & 1) && (h == 1 || h == 3)))) continue;
            check.solve(e, a);
            ++cases;
        }
    }
    assert(cases == (marked_center ? (internal ? 6 : 7) : 2));
    cout << "Marked, internal " << internal << ", marked center " << marked_center
         << ", prefixes";
    for (int i = check.k; i >= 1; --i) cout << " " << check.nodes[i];
    cout << ", graph tests " << check.tests << ", surviving " << check.survivors << endl;
}

int main(int argc, char **argv) {
    assert(argc == 2);
    prepare();
    types = read_types(argv[1], 67);
    for (const auto &t : types) shapes.emplace_back(t);
    for (bool internal : {false, true}) {
        unmarked(internal);
        marked(internal, true);
        marked(internal, false);
    }
}
