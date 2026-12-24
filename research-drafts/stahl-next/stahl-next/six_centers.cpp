// At most five retained sites from six lists. See six-centers.md.
#include "matching_sites.hpp"

// Multiply expectations by pool size. Every missed quadruple
// contributes at most four, with its extra site charged separately.
bool enough(const Row &h, const Matchings &pool, int missed, int omit = -1) {
    int cost = 4*missed*int(pool.count());
    int t = h.size();
    if (t < 6) cost += (24-4*t)*most(fives,pool);
    for (int i = 0; i < t; ++i)
        if (i != omit) cost += most(extras[h[i]],pool);
    return cost < 6*int(pool.count());
}

struct Counts {
    int shapes = 0, basic = 0, empty = 0, refined = 0, avoid = 0, forced = 0;

    void check(const Row &h) {
        ++shapes;
        int t = h.size();
        Matchings all, one;
        all.set();
        for (int a : h) {
            one = (one & ~retained[a]) | (all & retained[a]);
            all &= ~retained[a];
        }
        int peak = most(fives,all);
        // Four or five arbitrary quadruple groups plus individual sites.
        // Repetitions of the quadruples only decrease the trace count.
        if (t <= 5) {
            int single = t <= 4 ? 11 : 8;
            if (single*peak >= 6*int(all.count())) {
                assert(h == Row({15,113,402,676}) && all.count() == 318 && peak == 186);
                Matchings thin = all;
                int removed = 0;
                for (int f : fives) if (frequency(f,all) == peak) {
                    thin &= ~retained[f];
                    ++removed;
                }
                assert(removed == 2 && thin.count() == 72 && most(fives,thin) == 32);
                assert(single*most(fives,thin) < 6*int(thin.count()));
                cout << "Four traces plus eleven sites, reduced pool 72, peak 32" << endl;
            }
        }
        // Three lists plus twelve sites. With a prescribed pair,
        // three lists plus two sites still fit.
        if (t <= 3) {
            assert((24-3*t)*peak < 6*int(all.count()));
            for (int x = 0; x < 4096; ++x) if (__builtin_popcount(x) == 2) {
                Matchings pair = all & ~retained[x];
                // A pair fails to be retained exactly when it is an edge.
                assert((14-3*t)*most(fives,pair) < 6*int(pair.count()));
            }
        }
        if ((24-3*t)*peak < 6*int(all.count())) {
            ++basic;
            return;
        }

        if (all.none()) {
            assert(t == 6 && one.any());
            ++empty;
        }
        const auto &pool = all.any() ? all : one;
        if (enough(h,pool,all.none())) {
            ++refined;
            return;
        }
        if (all.any()) {
            Matchings thin = all;
            for (int f : fives)
                if (frequency(f,all) == peak) thin &= ~retained[f];
            assert(enough(h,thin,0));
            ++avoid;
            return;
        }

        // Six extras would have to contribute at least two per matching.
        // One extra has frequency at least one third. Avoid that site.
        assert(t == 6);
        int branches = 0;
        for (int i = 0; i < t; ++i)
            for (int f : extras[h[i]]) if (3*frequency(f,one) >= int(one.count())) {
                assert(enough(h,one & ~retained[f],1,i));
                ++branches;
            }
        cout << "One miss, pool " << one.count() << ", frequent sites " << branches << endl;
        assert(branches > 0);
        ++forced;
    }
};

int main() {
#ifdef NDEBUG
#error Assertions required
#endif
    array<int,12> mate{};
    pairings(4095,mate);
    assert(total == 10395);
    for (int f = 0; f < (1<<12); ++f) {
        if (__builtin_popcount(f) == 4) fours.push_back(f);
        if (__builtin_popcount(f) == 5) fives.push_back(f);
    }
    for (int a : fours)
        for (int f : fives)
            if (__builtin_popcount(f & a) >= 3) extras[a].push_back(f);

    const int expected[] = {1,1,4,25,263,4771,140767};
    vector<Row> states(1);
    for (int t = 0; t <= 6; ++t) {
        Counts s;
        vector<Row> next;
        for (auto h : states) {
            s.check(h);
            if (t == 6) continue;
            for (int x : fours) {
                if (!h.empty() && x <= h.back()) continue;
                if (!first_in_cells(h,x)) continue;
                h.push_back(x);
                if (canonical(h) == h) next.push_back(h);
                h.pop_back();
            }
        }
        assert(s.shapes == expected[t]);
        assert(s.shapes == s.basic+s.refined+s.avoid+s.forced);
        cout << "Traces " << t << ", shapes " << s.shapes << ", empty " << s.empty
             << ", basic " << s.basic << ", refined " << s.refined << ", avoid "
             << s.avoid << ", forced " << s.forced << endl;
        states = move(next);
    }
}
