// Unmarked restrictions to nine points. See returning-centers.md.
#include "two_colors.hpp"
#include <iostream>
#include <vector>
using namespace std;

struct Check {
    static constexpr int full = (1 << 9)-1;
    using Set = bitset<126>;
    vector<int> sites;
    TwoColors<126> solver;
    int compatible = 0;

    Check() {
        for (int s = 0; s <= full; ++s) if (__builtin_popcount(s) == 4) sites.push_back(s);
        assert(sites.size() == 126);
        for (int i = 0; i < 126; ++i) for (int j = 0; j < 126; ++j)
            if (!(sites[i] & sites[j])) solver.adj[i].set(j);
    }

    // One six-set without internal constraints, or two five-sets with
    // disjoint triples taking distinct colors. In the latter case require
    // both complementary four-sets missing, possibly exempt one triple.
    void test(int a, int b, int exempt, int lower) {
        vector<int> triples, prior;
        vector<Set> forbidden;
        Set missing;
        for (int i = 0; i < 126; ++i)
            if (b && (sites[i] == (full ^ a) || sites[i] == (full ^ b))) missing.set(i);
        for (int t = 0; t <= full; ++t) {
            if (__builtin_popcount(t) != 3 || ((t & ~a) && ((t & ~b) || t == exempt))) continue;
            int adj = 0;
            if (b) for (size_t j = 0; j < triples.size(); ++j)
                if (!(t & triples[j])) adj |= 1 << j;
            triples.push_back(t);
            prior.push_back(adj);
            Set f;
            for (int i = 0; i < 126; ++i) if (!(sites[i] & t)) f.set(i);
            forbidden.push_back(f);
        }
        int n = triples.size();
        assert(n > 0 && n <= 20);
        // Fix the color of the last triple by color symmetry.
        for (int mask = 0; mask < (1 << (n-1)); ++mask) {
            Set unavailable[2] = {missing, missing};
            bool ok = true;
            for (int i = 0; i < n; ++i) {
                int c = (mask >> i) & 1;
                if (prior[i] & (c ? mask : ~mask)) {
                    ok = false;
                    break;
                }
                unavailable[c] |= forbidden[i];
            }
            if (!ok) continue;
            ++compatible;
            Set x = unavailable[1] & ~unavailable[0], y = unavailable[0] & ~unavailable[1];
            Set free = ~(unavailable[0] | unavailable[1]);
            int need = (unavailable[0] & unavailable[1]).count();
            if (need < lower) assert(!solver.possible(x, y, free, lower-1-need));
        }
    }

    void report(int distance, bool omit, int lower) {
        cout << "distance " << distance << " omit " << omit << " lower " << lower
             << " assignments " << compatible << " search nodes " << solver.calls << endl;
        compatible = 0;
        solver.calls = 0;
    }
};

int main() {
    Check check;
    check.test(63, 0, 0, 33);
    check.report(0, false, 33);
    for (int d = 1; d <= 4; ++d) {
        int a = 31, b = a << d;
        int lower = d == 1 ? 32 : 35;
        check.test(a, b, 0, lower);
        check.report(d, false, lower);
        if (d == 2 || d == 4) {
            for (int t = 0; t <= check.full; ++t)
                if (__builtin_popcount(t) == 3 && !(t & ~b)) check.test(a, b, t, 35);
            check.report(d, true, 35);
        }
    }
}
