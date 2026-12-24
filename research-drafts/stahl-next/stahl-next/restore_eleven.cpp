// Two size-101 classes whose centers cancel both marks. See two-eleven.md.
#include "eleven_demand.hpp"
#include "two_colors.hpp"

struct Exception {
    Family member, omitted;
};

struct Restore {
    const vector<Type> &types;
    vector<Exception> options;
    TwoColors<192> solver;
    int pairs = 0, skipped = 0, feasible = 0, thirds = 0, relaxed = 0;
    int singles = 0, doubles = 0;

    explicit Restore(const vector<Type> &types) : types(types) {
        for (int z = 0; z < N; ++z)
            for (int i = 0; i < V; ++i) if (!star[z][i]) {
                Exception e;
                e.member.set(i);
                e.omitted = star[z] & disjoint[i];
                assert(e.omitted.count() == 20);
                options.push_back(e);
            }
        assert(options.size() == 2310);
    }

    static bool last(const Row &d, int cap, int loss) {
        return mass(d) <= cap+loss &&
            one_color(d[0], loss - int(d[1].count()) - int(d[2].count()));
    }

    // zero, one, two are nested. Each contains sites with at most
    // that many payments from the three fixed ordinary families.
    void restore(const Family &zero, const Family &one, const Family &two, int cap) {
        vector<Exception> possible;
        for (const auto &e : options) {
            Row d{zero | (one & e.omitted), zero & e.omitted, {}};
            if (last(pay(d, e.member), cap, 27)) possible.push_back(e);
        }
        singles += possible.size();
        for (size_t i = 0; i < possible.size(); ++i) for (size_t j = 0; j <= i; ++j) {
            ++doubles;
            const auto &a = possible[i], &b = possible[j];
            Family either = a.omitted | b.omitted;
            Family both = a.omitted & b.omitted;
            Row d{zero | (one & either) | (two & both),
                  (zero & either) | (one & both), zero & both};
            d = pay(pay(d, a.member), b.member);
            assert(!last(d, cap, 26));
        }
    }

    // Preserve the full multiplicity function of the two fixed classes.
    vector<vector<int>> cells(const Family &zero, const Family &twice) {
        vector<vector<int>> groups;
        for (int a = 0; a < N; ++a) {
            auto fits = [&](const vector<int> &g) {
                for (const auto *f : {&zero, &twice})
                    for (auto i = f->_Find_first(); i < V; i = f->_Find_next(i))
                        if (!(*f)[interchange[a][g.front()][i]]) return false;
                return true;
            };
            auto i = find_if(groups.begin(), groups.end(), fits);
            if (i == groups.end()) groups.push_back({a});
            else i->push_back(a);
        }
        return groups;
    }

    void third(const Type &a, const Family &b) {
        ++pairs;
        Family r = ~(a.family | b), twice = a.family & b;
        for (const auto &u : nine) if ((r & u).count() > 96 + 28) {
            ++skipped;
            return;
        }
        assert(r.count() <= 192);
        int site[192], n = 0;
        bitset<192> all;
        for (auto i = r._Find_first(); i < V; i = r._Find_next(i)) {
            site[n] = i;
            all.set(n);
            solver.adj[n].reset();
            for (int j = 0; j < n; ++j) if (disjoint[i][site[j]])
                solver.adj[n].set(j), solver.adj[j].set(n);
            ++n;
        }
        if (!solver.possible({}, {}, all, 28)) return;
        ++feasible;
        int g = V - a.size - n; // gain of the second family
        auto groups = cells(r, twice);
        int needed = 342 - a.size - int(b.count());
        assert(needed >= 158);
        for (const auto &t : types) if (t.size <= a.size && 2*t.size >= needed) {
            auto visit = [&](const Family &f) {
                if (int((r & f).count()) > g) return;
                ++thirds;
                Family zero = r & ~f;
                if (!one_color(zero, 28)) return;
                ++relaxed;
                restore(zero, r | (~twice & ~f), ~(twice & f), t.size);
            };
            int need = n - 28 - min(t.size, g);
            Place<decltype(visit)> place{groups, t, r, r, visit};
            place.run(0, 0, t.size-need, t.size-need, {});
        }
    }

    void run() {
        for (const auto &a : types) if (86 <= a.size && a.size <= 92) {
            int need = (302 - a.size + 2) / 3;
            assert(need >= 70);
            Family fresh = ~a.family;
            for (const auto &t : types)
                if (need <= t.size && t.size <= a.size && 3*a.size + t.size >= 342) {
                    auto visit = [&](const Family &f) { third(a, f); };
                    Place<decltype(visit)> place{a.cells, t, fresh, fresh, visit};
                    place.run(0, 0, t.size-need, t.size-need, {});
                }
            cout << "Largest " << a.size << ", pairs " << pairs << ", nine-point "
                 << skipped << ", feasible " << feasible << ", two-color calls "
                 << solver.calls << ", thirds " << thirds << ", relaxed " << relaxed
                 << ", single restorations " << singles << ", double tests " << doubles << endl;
        }
        assert(feasible == 6 && relaxed == 14 && doubles == 24);
    }
};

int main(int argc, char **argv) {
    assert(argc == 2);
    prepare();
    const auto types = read_types(argv[1]);
    Restore(types).run();
}
