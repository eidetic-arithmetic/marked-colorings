// Keep at most nine list entries beside one or two prescribed traces.
// See mixed-lists.md.
#include "matching_pools.hpp"
#ifdef NDEBUG
#error Assertions required
#endif

int main() {
    array<int,12> mate{};
    pairings(4095,mate);
    assert(total == 10395);
    Row pairs, triples;
    for (int f = 0; f < 4096; ++f) {
        if (__builtin_popcount(f) == 2) pairs.push_back(f);
        if (__builtin_popcount(f) == 3) triples.push_back(f);
        if (__builtin_popcount(f) == 4) fours.push_back(f);
        if (__builtin_popcount(f) == 5) fives.push_back(f);
    }
    // P, T, PT, TT. A negative entry skips the test.
    const int sites[4][6] = {{26,21,15,9,7,2}, {33,28,21,15,11,7},
                             {17,12,7,2,-1,-1}, {23,16,11,7,3,-1}};
    vector<Row> states(1);
    for (int t = 0; t <= 5; ++t) {
        array<int,4> counts{};
        vector<Row> next;
        for (auto a : states) {
            Pools pool = split(a);
            for (int r = 0; r < 4; ++r) {
                int h = sites[r][t];
                if (h < 0) continue;
                for (int x : (r & 1) ? triples : pairs) if (first_in_cells(a,x)) {
                    if (r < 2) {
                        assert(works(pool,x,0,h));
                        ++counts[r];
                    } else {
                        a.push_back(x);
                        for (int y : triples) if (first_in_cells(a,y)) {
                            assert(works(pool,x,y,h));
                            ++counts[r];
                        }
                        a.pop_back();
                    }
                }
            }
            if (t == 5) continue;
            for (int x : fours) {
                if (!a.empty() && x < a.back()) continue;
                if (!first_in_cells(a,x)) continue;
                a.push_back(x);
                if (canonical(a) == a) next.push_back(a);
                a.pop_back();
            }
        }
        cout << t << " quadruples, multisets " << states.size() << ", P T PT TT";
        for (int n : counts) cout << " " << n;
        cout << endl;
        states = move(next);
    }
}
