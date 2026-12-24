// Two prescribed triples on twelve points. See last-triples.md.
#include "matching_pools.hpp"
#ifdef NDEBUG
#error Assertions required
#endif

// Five unrestricted sites and one close to each of the three four-sets.
bool close_sites(const Pools &pool, int x, int y, const Row &a) {
    Matchings hit = ~retained[x] & ~retained[y];
    for (int mask = 1; mask < 8; ++mask) {
        Matchings active;
        int budget = 0;
        for (int i = 0; i <= 2; ++i) if ((mask >> i) & 1) {
            Matchings part = pool[i] & hit;
            budget += (10-4*i)*int(part.count());
            active |= part;
        }
        if (!budget) continue;
        int cost = 5*most(fives,active);
        for (int i = 0; i < 3; ++i) cost += most(extras[a[i]],active);
        if (cost < budget) return true;
    }
    return false;
}

int main() {
    array<int,12> mate{};
    pairings(4095,mate);
    assert(total == 10395);
    Row triples;
    for (int f = 0; f < 4096; ++f) {
        if (__builtin_popcount(f) == 3) triples.push_back(f);
        if (__builtin_popcount(f) == 4) fours.push_back(f);
        if (__builtin_popcount(f) == 5) fives.push_back(f);
    }
    for (int q : fours) for (int f : fives)
        if (__builtin_popcount(q & f) >= 3) extras[q].push_back(f);

    vector<Row> states(1);
    for (int t = 0; t <= 4; ++t) {
        int cases = 0, refined = 0;
        vector<Row> next;
        for (auto a : states) {
            if (t >= 3) {
                Pools pool = split(a);
                for (int x : triples) if (first_in_cells(a,x)) {
                    a.push_back(x);
                    for (int y : triples) if (first_in_cells(a,y)) {
                        if (t == 4 && x != y && (x & y)) continue;
                        ++cases;
                        if (works(pool,x,y,t == 3 ? 8 : 4)) continue;
                        ++refined;
                        assert(t == 3);
                        assert(close_sites(pool,x,y,a));
                    }
                    a.pop_back();
                }
            }
            if (t == 4) continue;
            for (int q : fours) {
                if (!a.empty() && q < a.back()) continue;
                if (!first_in_cells(a,q)) continue;
                a.push_back(q);
                if (canonical(a) == a) next.push_back(a);
                a.pop_back();
            }
        }
        if (t >= 3)
            cout << t << " four-sets, lists " << states.size() << ", cases "
                 << cases << ", refinements " << refined << endl;
        states = move(next);
    }
}
