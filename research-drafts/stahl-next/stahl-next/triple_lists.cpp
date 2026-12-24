// Prescribe one edge in a triple alongside five lists. See triple-lists.md.
#include "matching_sites.hpp"
#ifdef NDEBUG
#error Assertions required
#endif

int main() {
    array<int,12> mate{};
    pairings(4095,mate);
    assert(total == 10395);
    Row triples;
    for (int s = 0; s < 4096; ++s) {
        if (__builtin_popcount(s) == 3) triples.push_back(s);
        if (__builtin_popcount(s) == 4) fours.push_back(s);
        if (__builtin_popcount(s) == 5) fives.push_back(s);
    }
    const int expected[] = {1,1,4,25,263,4771};
    vector<Row> states(1);
    for (int t = 0; t <= 5; ++t) {
        assert(int(states.size()) == expected[t]);
        int n = 0, empty = 0, second = 0;
        vector<Row> next;
        for (auto h : states) {
            Matchings all, one;
            all.set();
            for (int q : h) {
                one = (one & ~retained[q]) | (all & retained[q]);
                all &= ~retained[q];
            }
            int sites = 22-3*t;
            for (int b : triples) if (first_in_cells(h,b)) {
                ++n;
                Matchings pool = all & ~retained[b];
                int k = pool.count();
                if (k) {
                    if (sites < 10 || sites*most(fives,pool) < 10*k) continue;
                } else {
                    assert(t == 5);
                    ++empty;
                }
                ++second;
                Matchings extra = one & ~retained[b];
                int j = extra.count();
                // The one missed four-set contributes at most four.
                assert(sites*most(fives,pool|extra) < 10*k+6*j);
            }
            if (t == 5) continue;
            for (int x : fours) {
                if (!h.empty() && x <= h.back()) continue;
                if (!first_in_cells(h,x)) continue;
                h.push_back(x);
                if (canonical(h) == h) next.push_back(h);
                h.pop_back();
            }
        }
        cout << t << " four-sets, triple cases " << n << ", empty " << empty
             << ", enlarged pools " << second << endl;
        states = move(next);
    }
}
