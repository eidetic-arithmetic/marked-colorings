// At most five retained sites from six lists. See six-centers.md.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;

using Row = vector<int>;
using Matchings = bitset<10395>;
Matchings retained[1<<12];
int total;
vector<int> fours, fives;
vector<int> extras[1<<12];

void pairings(int left, array<int,12> &mate) {
    if (!left) {
        assert(total < int(retained[0].size()));
        int peers[1<<12]{};
        for (int f = 1; f < (1<<12); ++f) {
            peers[f] = peers[f & (f-1)] | (1 << mate[__builtin_ctz(f)]);
            if (!(peers[f] & f)) retained[f].set(total);
        }
        ++total;
        return;
    }
    int i = __builtin_ctz(left);
    left ^= 1<<i;
    for (int bits = left; bits; bits &= bits-1) {
        int j = __builtin_ctz(bits);
        mate[i] = j;
        mate[j] = i;
        pairings(left ^ (1<<j), mate);
    }
}

// Lexicographically first list of row masks under permutations of
// the rows and the twelve points. Blocks run from low to high bits.
Row canonical(const Row &h) {
    int t = h.size();
    Row best(t,4096), v(t);
    auto visit = [&](auto &self, int i, int used, const Row &blocks) -> void {
        if (i == t) {
            best = min(best,v);
            return;
        }
        int least = 4096, choices = 0;
        for (int j = 0; j < t; ++j) if (!(used>>j & 1)) {
            int mask = 0, shift = 0;
            for (int block : blocks) {
                int weight = __builtin_popcount(block & h[j]);
                mask |= ((1<<weight)-1) << shift;
                shift += __builtin_popcount(block);
            }
            if (mask < least) {
                least = mask;
                choices = 0;
            }
            if (mask == least) choices |= 1<<j;
        }
        v[i] = least;
        if (lexicographical_compare(best.begin(), best.begin()+i+1,
                                    v.begin(), v.begin()+i+1)) return;
        for (; choices; choices &= choices-1) {
            int j = __builtin_ctz(choices);
            Row next;
            for (int block : blocks) {
                if (block & h[j]) next.push_back(block & h[j]);
                if (block & ~h[j]) next.push_back(block & ~h[j]);
            }
            self(self, i+1, used | (1<<j), next);
        }
    };
    visit(visit,0,0,{4095});
    return best;
}

// The new row must use the lowest available bits of each cell.
bool first_in_cells(const Row &h, int x) {
    for (int bits = x; bits; bits &= bits-1) {
        int j = __builtin_ctz(bits);
        int earlier = (1<<j)-1;
        for (int a : h) earlier &= (a>>j & 1) ? a : ~a;
        if (earlier & ~x) return false;
    }
    return true;
}

int frequency(int f, const Matchings &pool) {
    return (pool & retained[f]).count();
}

int most(const Row &sites, const Matchings &pool) {
    int peak = 0;
    for (int f : sites) peak = max(peak,frequency(f,pool));
    return peak;
}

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
