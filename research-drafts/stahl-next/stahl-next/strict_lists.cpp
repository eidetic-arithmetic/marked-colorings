// One prescribed trace and extras close to the four-sets. See strict-lists.md.
#include "matching_pools.hpp"
#ifdef NDEBUG
#error Assertions required
#endif

// With three quadruples, hit a pair and absorb ten sites, one of which
// meets a specified quadruple in at least three points.
void three(const Row &a, const Pools &before, int x) {
    for (int q : a) {
        bool ok = false;
        for (int mask = 1; mask < 8; ++mask) {
            Matchings pool;
            int b = 0;
            for (int i = 0; i <= 2; ++i) if ((mask>>i) & 1) {
                Matchings part = before[i] & ~retained[x];
                b += (10-4*i)*int(part.count());
                pool |= part;
            }
            if (9*most(fives,pool)+most(extras[q],pool) < b) {
                ok = true;
                break;
            }
        }
        assert(ok);
    }
}

// Five quadruples. On every matching still under consideration two
// quadruples remain. Can the extras cover every matching twice?
int nodes;
bool cover(const Row &left, Matchings twice, Matchings once) {
    ++nodes;
    int due = 2*int(twice.count())+int(once.count());
    if (!due) return true;
    if (left.empty()) return false;
    Matchings active = twice | once;
    int room = 0;
    for (int a : left) room += most(extras[a],active);
    if (room < due) return false;
    for (int i = 0; i < int(left.size()); ++i) {
        Row tail = left;
        tail.erase(tail.begin()+i);
        for (int f : extras[left[i]]) {
            if (frequency(f,active)*int(left.size()) < due) continue;
            if (cover(tail, twice & ~retained[f],
                      (once & ~retained[f]) | (twice & retained[f]))) return true;
        }
    }
    return false;
}

void five(const Row &a, const Pools &before, int x, int h) {
    assert((before[0] & ~retained[x]).none() && (before[1] & ~retained[x]).none());
    Matchings pool = before[2] & ~retained[x];
    for (int bits = 0; bits < 32; ++bits) if (__builtin_popcount(bits) == 3) {
        Row fixed, rest;
        for (int i = 0; i < 5; ++i)
            ((bits>>i & 1) ? fixed : rest).push_back(a[i]);
        if (h == 3) {
            assert(!cover(fixed,pool,{}));
            continue;
        }
        // Choose a triple in each of three quadruples. Any two of
        // these triples must be equal or disjoint.
        for (int m = 0; m < 64; ++m) {
            Row triples;
            bool ok = true;
            for (int i = 0; i < 3; ++i) {
                int y = fixed[i];
                for (int r = 0; r < ((m>>(2*i)) & 3); ++r) y &= y-1;
                int t = fixed[i] ^ (y & -y);
                for (int u : triples) if (t != u && (t & u)) ok = false;
                triples.push_back(t);
            }
            if (!ok) continue;
            for (int q : rest) {
                triples.push_back(q);
                assert(!cover(triples,pool,{}));
                triples.pop_back();
            }
        }
    }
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
    for (const Row &sets : {triples, fours}) for (int t : sets)
        for (int f : fives) if (__builtin_popcount(f & t) >= 3)
            extras[t].push_back(f);

    vector<Row> states(1);
    for (int t = 0; t <= 6; ++t) {
        int cases = 0, first = 0, second = 0;
        vector<Row> next;
        for (auto a : states) {
            Pools pool = split(a);
            if (t == 3 || t == 5) for (int x : pairs) if (first_in_cells(a,x)) {
                ++cases;
                if (t == 3) {
                    if (works(pool,x,0,10)) continue;
                    ++first;
                    three(a,pool,x);
                } else {
                    if (works(pool,x,0,4)) continue;
                    ++second;
                    five(a,pool,x,4);
                    if (works(pool,x,0,3)) continue;
                    ++first;
                    five(a,pool,x,3);
                }
            }
            if (t == 6) {
                for (int x : triples) if (first_in_cells(a,x)) {
                    ++cases;
                    assert(works(pool,x,0,3));
                }
                continue;
            }
            for (int q : fours) {
                if (!a.empty() && q < a.back()) continue;
                if (!first_in_cells(a,q)) continue;
                a.push_back(q);
                if (canonical(a) == a) next.push_back(a);
                a.pop_back();
            }
        }
        if (cases) cout << t << " quadruples, multisets " << states.size()
                        << ", cases " << cases << ", refinements " << first
                        << " " << second << ", cover calls " << nodes << endl;
        states = move(next);
    }
}
