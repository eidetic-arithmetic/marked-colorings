// Keep at most nine list entries beside one or two prescribed traces.
// See mixed-lists.md.
#include "matching_sites.hpp"
#ifdef NDEBUG
#error Assertions required
#endif

using Pools = array<Matchings,3>;

// Among pairings hitting x (and y if nonzero), use a nonempty union of
// pools retaining i four-sets. A retained four-set costs at most four.
bool works(const Pools &before, int x, int y, int h) {
    Pools after;
    array<int,3> budget;
    Matchings hit = ~retained[x];
    if (y) hit &= ~retained[y];
    for (int i = 0; i <= 2; ++i) {
        after[i] = before[i] & hit;
        budget[i] = (10-4*i)*int(after[i].count());
        if (budget[i] && h < 10-4*i) return true;
    }
    for (int mask : {1,3,2,7,5,6,4}) {
        int b = 0;
        Matchings pool;
        for (int i = 0; i <= 2; ++i) if (mask>>i & 1) {
            b += budget[i];
            pool |= after[i];
        }
        if (!b) continue;
        bool ok = true;
        for (int f : fives) if (h*frequency(f,pool) >= b) {
            ok = false;
            break;
        }
        if (ok) return true;
    }
    return false;
}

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
            Pools pool;
            pool[0].set();
            for (int q : a) for (int i = 2; i >= 0; --i) {
                pool[i] &= ~retained[q];
                if (i) pool[i] |= pool[i-1] & retained[q];
            }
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
