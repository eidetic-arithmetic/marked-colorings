// The short nine-point proof and the unmarked and marked ten-point calculations.
// See marked-nine.md, six.md, marked-ten.md and nonstar-ten.md. GNU C++17.
#ifdef NDEBUG
#error "The assertions are part of the proof."
#endif
#include "two_colors.hpp"
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;
using Link = uint64_t;

int count_bits(Link x) { return __builtin_popcountll(x); }
int first(Link x) { return __builtin_ctzll(x); }

template<int N>
struct Small {
    static_assert(N == 9 || N == 10);
    static constexpr int vertices = N == 9 ? 126 : 210;
    static constexpr int traces = N == 9 ? 35 : 56;
    static constexpr int cutoff = 13 * N - 68;    // one above Frankl–Wang
    static constexpr int maximum = N == 9 ? 53 : 75;
    static constexpr int second = N == 9 ? 51 : 70;
    static constexpr int min_sum = cutoff - (N - 2) * (N - 3) / 2;
    static constexpr Link triples = (Link(1) << traces) - 1;
    using Family = bitset<vertices>;
    using Demand = array<Family, 3>;  // demand at least 1, 2, 3

    array<Link, traces> disjoint{};
    array<int, traces> triple{};
    array<int, vertices> vertex{};
    array<int, (1 << N)> index_of{};
    array<Family, vertices> conflicts{};
    array<Family, N> star{};
    array<vector<Family>, maximum + 1> families;
    vector<pair<Link, Link>> links;

    // P,Q are closed under taking all triples meeting the opposite side.
    // Orient a final pair with |P| <= |Q|. P increases and Q decreases.
    void grow(Link P, Link Q, int start) {
        int p = count_bits(P), q = count_bits(Q);
        if (p > q || 2 * q < min_sum) return;
        if (p && p + q >= min_sum) links.emplace_back(P, Q);
        for (Link choices = (triples ^ P) & (~Link(0) << start);
             choices; choices &= choices - 1) {
            int x = first(choices);
            Link B = Q & ~disjoint[x];
            if (count_bits(B) <= p || 2 * count_bits(B) < min_sum) continue;
            Link A = P;
            for (Link v = triples ^ P; v; v &= v - 1)
                if (!(disjoint[first(v)] & B)) A |= v & -v;
            // x must be the least newly introduced triple.
            if (!((A ^ P) & ((Link(1) << x) - 1))) grow(A, B, x + 1);
        }
    }

    void generate() {
        int t = 0, v = 0;
        for (int x = 0; x < (1 << N); ++x) {
            if (x < (1 << (N - 2)) && count_bits(x) == 3) triple[t++] = x;
            if (count_bits(x) == 4) {
                index_of[x] = v;
                vertex[v] = x;
                for (int i = 0; i < N; ++i) if (x >> i & 1) star[i].set(v);
                ++v;
            }
        }
        assert(t == traces && v == vertices);
        for (int i = 0; i < t; ++i) for (int j = 0; j < t; ++j)
            if (!(triple[i] & triple[j])) disjoint[i] |= Link(1) << j;
        for (int i = 0; i < v; ++i) for (int j = 0; j < v; ++j)
            if (!(vertex[i] & vertex[j])) conflicts[i].set(j);
        grow(0, triples, 0);
        cout << links.size() << " link pairs\n";
        unordered_set<Family> seen;
        for (int a = 0; a < N; ++a) for (int b = 0; b < N; ++b) if (a != b) {
            int ground[N - 2], left[traces], right[traces], m = 0;
            for (int i = 0; i < N; ++i) if (i != a && i != b) ground[m++] = i;
            for (int i = 0; i < traces; ++i) {
                int s = 0;
                for (int x = triple[i]; x; x &= x - 1) s |= 1 << ground[first(x)];
                left[i] = index_of[s | (1 << a)];
                right[i] = index_of[s | (1 << b)];
            }
            Family both = star[a] & star[b];
            for (auto [P, Q] : links) {
                Family f = both;
                for (Link x = P; x; x &= x - 1) f.set(left[first(x)]);
                for (Link x = Q; x; x &= x - 1) f.set(right[first(x)]);
                if (!seen.insert(f).second) continue;
                int n = f.count();
                assert(cutoff <= n && n <= maximum);
                if (n > second) {
                    assert(n == maximum);
                    assert(any_of(star.begin(), star.end(),
                                  [&](Family s) { return (f & ~s).count() == 1; }));
                }
                families[n].push_back(f);
            }
        }
        for (int n = maximum; n >= cutoff; --n)
            if (!families[n].empty()) cout << n << " members: " << families[n].size() << '\n';
    }

    struct Hash {
        size_t operator()(const Demand &d) const {
            size_t h = 0;
            for (const auto &layer : d) h = h * 1000000007 + hash<Family>{}(layer);
            return h;
        }
    };
    using States = unordered_set<Demand, Hash>;

    // A permutation, not necessarily a canonical representative. Only equal
    // demand vectors after relabeling are identified, including all layers.
    Demand relabel(const Demand &d) {
        array<int, N> degree{}, order{}, image{};
        iota(order.begin(), order.end(), 0);
        for (int i = 0; i < N; ++i)
            for (const auto &layer : d) degree[i] += (layer & star[i]).count();
        sort(order.begin(), order.end(), [&](int i, int j) {
            return make_pair(degree[i], i) < make_pair(degree[j], j);
        });
        for (int i = 0; i < N; ++i) image[order[i]] = 1 << i;
        Demand r{};
        for (size_t i = d[0]._Find_first(); i < vertices; i = d[0]._Find_next(i)) {
            int s = 0;
            for (int x = vertex[i]; x; x &= x - 1) s |= image[first(x)];
            for (int j = 0; j < 3 && d[j][i]; ++j) r[j].set(index_of[s]);
        }
        return r;
    }

    // Check the unmarked problem on nine, then one mark. The last
    // color may be any intersecting subfamily of the residual support.
    // At one mark exclude equality too for nonstars (Nine-Inverse.md).
    void check_nine(bool marked) {
        const int loss = marked ? 30 : 29;
        Family all;
        all.set();
        Demand start{all, marked ? star[0] : Family{}, {}};
        States rows;
        int need = (mass(start) - loss + (marked ? 2 : 1)) / (marked ? 3 : 2);
        assert(need >= cutoff);
        for (int n = maximum; n >= need; --n)
            for (const auto &f : families[n]) rows.insert(relabel(pay(start, f)));
        int last = 0;
        for (const auto &d : rows) {
            if (!marked) {
                ++last;
                assert(!can_delete(d[0], loss));
                continue;
            }
            int k = (mass(d) - loss + 1) / 2;
            assert(k >= cutoff);
            for (int n = maximum; n >= k; --n) for (const auto &f : families[n]) {
                if (int((d[0] & f).count()) < k) continue;
                auto r = pay(d, f);
                ++last;
                assert(!can_delete(r[0], loss - int(r[1].count())));
            }
        }
        cout << "Weight " << marked << ", rows " << rows.size()
             << ", last-color tests " << last << '\n';
    }

    // At equality, can all triples outside one miss still meet one
    // entire color? See marked-nine.md, "Extending an equality pair".
    void equality_nine() {
        static_assert(N == 9);
        States rows;
        for (int n = cutoff; n <= maximum; ++n)
            for (const auto &f : families[n]) rows.insert(relabel({f, {}, {}}));
        int tests = 0, covers = 0;
        for (const auto &d : rows) {
            const Family &a = d[0];
            for (int i = 0; i < vertices; ++i) if (!a[i]) {
                ++tests;
                Family possible = ~a;
                possible.reset(i);
                for (int t = 0; t < (1 << N); ++t) {
                    if (count_bits(t) != 3 || (t & vertex[i])) continue;
                    // If a triple is assigned to the first color, all
                    // its extensions were included before maximization.
                    bool full = true;
                    for (int j = 0; j < N; ++j) if (!(t >> j & 1))
                        if (!a[index_of[t | (1 << j)]]) full = false;
                    if (full) continue;
                    for (int v = 0; v < vertices; ++v)
                        if (!(t & vertex[v])) possible.reset(v);
                }
                int budget = 30 - int((~(a | possible)).count());
                if (budget < 0) continue;
                ++covers;
                assert(!can_delete(possible, budget));
            }
        }
        assert(rows.size() == 24 && tests == 1824);
        cout << tests << " equality tests, " << covers << " vertex covers\n";
    }

    // After four one-exception deletions at weight three.
    void projections() {
        States reps;
        for (int n = 66; n <= 70; ++n)
            for (const auto &f : families[n]) reps.insert(relabel({f, {}, {}}));
        size_t best = 0;
        for (const auto &row : reps) for (int n = 66; n <= 70; ++n)
            if (row[0].count() + n >= 136)
                for (const auto &f : families[n]) for (const auto &s : star)
                    best = max(best, ((row[0] | f) & ~s).count());
        cout << reps.size() << " first families, largest union on nine: " << best << '\n';
        assert(best < 96);
    }

    int mass(const Demand &d) { return d[0].count() + d[1].count() + d[2].count(); }

    Demand pay(const Demand &d, const Family &f) {
        return {(d[0] & ~f) | d[1], (d[1] & ~f) | d[2], d[2] & ~f};
    }

    // Can deletion of at most k vertices leave an intersecting family?
    bool can_delete(Family r, int k) {
        if (k < 0) return false;
        Family free = r;
        int budget = k;
        for (size_t i = free._Find_first(); i < vertices; i = free._Find_next(i)) {
            Family edge = conflicts[i] & free;
            if (edge.any()) {
                if (--budget < 0) return false;
                free.reset(i);
                free.reset(edge._Find_first());
            }
        }
        size_t v = 0;
        int degree = 0;
        for (size_t i = r._Find_first(); i < vertices; i = r._Find_next(i)) {
            int a = (conflicts[i] & r).count();
            if (a > degree) degree = a, v = i;
        }
        if (!degree) return true;
        r.reset(v);
        return can_delete(r, k - 1) ||
               (degree <= k && can_delete(r & ~conflicts[v], k - degree));
    }

    uint64_t two_calls = 0;
    void check_two(const Demand &d, int loss) {
        TwoColors<160> solver;
        bitset<160> all;
        int site[160], count = 0;
        assert(mass(d) <= 160 && d[2].none());
        for (const auto &f : d)
            for (auto i = f._Find_first(); i < vertices; i = f._Find_next(i)) {
                site[count] = i;
                all.set(count);
                for (int j = 0; j < count; ++j)
                    if (int(i) == site[j] || conflicts[i][site[j]])
                        solver.adj[count].set(j), solver.adj[j].set(count);
                ++count;
            }
        assert(!solver.possible({}, {}, all, loss));
        two_calls += solver.calls;
    }

    // Test the entire complement of one large maximal family. The other
    // two colors are unrestricted. No inequality on deleted layers is used.
    void unmarked_ten() {
        static_assert(N == 10);
        States rows;
        for (int n = maximum; n >= cutoff; --n)
            for (const auto &f : families[n]) rows.insert(relabel({~f, {}, {}}));
        assert(rows.size() == 42);
        two_calls = 0;
        int tests = 0, projections = 0;
        while (!rows.empty()) {
            // Discard only rows obtained from this one by actual point swaps.
            vector<Demand> orbit{*rows.begin()};
            rows.erase(rows.begin());
            for (size_t z = 0; z < orbit.size(); ++z) {
                const Family a = orbit[z][0];
                for (int i = 0; i < N; ++i) for (int j = 0; j < i; ++j) {
                    const int both = (1 << i) | (1 << j);
                    Family b;
                    for (auto h = a._Find_first(); h < vertices; h = a._Find_next(h)) {
                        int v = vertex[h];
                        if (count_bits(v & both) == 1) v ^= both;
                        b.set(index_of[v]);
                    }
                    Demand r{b, {}, {}};
                    if (rows.erase(r)) orbit.push_back(r);
                }
            }
            const Demand &d = orbit.front();
            if (any_of(star.begin(), star.end(), [&](const Family &s) {
                return (~d[0] & ~s).count() < 4;
            })) {
                ++projections;  // The two other colors miss at least 30 on nine.
            } else {
                ++tests;
                check_two(d, 26);
            }
        }
        cout << "Unmarked ten: 42 rows, " << projections << " projections, "
             << tests << " two-color tests (" << two_calls << " calls)" << endl;
    }

    void check_ten(int colors, States rows, int loss, int top) {
        cout << colors << " colors left, loss " << loss << ", rows " << rows.size();
        for (int j = colors; j > 2; --j) {
            States next;
            for (const auto &d : rows) {
                int need = (mass(d) - loss + j - 1) / j;
                assert(need >= cutoff);
                for (int n = top; n >= need; --n)
                    for (const auto &f : families[n])
                        if (int((d[0] & f).count()) >= need) next.insert(relabel(pay(d, f)));
            }
            rows.swap(next);
            cout << " -> " << rows.size();
        }
        long long subgrounds = 0, last = 0, two = 0;
        two_calls = 0;
        for (const auto &d : rows) {
            // Two colors miss at least 30 ordinary four-sets on nine points.
            if (any_of(star.begin(), star.end(), [&](const Family &s) {
                return int((~d[0] & ~s).count()) + loss < 30;
            })) {
                ++subgrounds;
                continue;
            }
            int total = mass(d), need = (total - loss + 1) / 2;
            if (need < cutoff) {
                // On eight points two colors together supply at most 70.
                bool found = false;
                for (int i = 0; i < N; ++i) for (int j = 0; j < i; ++j) {
                    Family u = ~(star[i] | star[j]);
                    if (int((u & d[0]).count() + (u & d[1]).count() + (u & d[2]).count())
                        > 70 + loss)
                        found = true;
                }
                if (found) ++subgrounds;
                else {
                    assert(loss == 28);
                    ++two;
                    check_two(d, loss);
                }
                continue;
            }
            for (int n = top; n >= need; --n) for (const auto &f : families[n]) {
                int gain = (d[0] & f).count();
                if (gain < need) continue;
                Family support = (d[0] & ~f) | d[1];
                int repeated = total - gain - int(support.count());
                ++last;
                assert(!can_delete(support, loss - repeated));
            }
        }
        cout << ", subgrounds " << subgrounds << ", last-color tests " << last
             << ", two colors " << two << " (" << two_calls << " calls)" << endl;
    }

    void run(bool boundary = false) {
        cout << N << " points\n";
        generate();
        if constexpr (N == 9) {
            check_nine(false);
            check_nine(true);
            equality_nine();
        } else {
            Family all;
            all.set();
            Demand single{all, star[0], {}};
            if (boundary) {
                check_ten(4, {single}, 28, second);
                States first;
                for (const auto &f : families[maximum])
                    if ((f & ~star[0]).count() == 1) first.insert(relabel(pay(single, f)));
                assert(first.size() == 1);
                check_ten(3, first, 28, second);
            } else {
                projections();
                check_ten(4, {single}, 26, maximum);
                check_ten(5, {{all, star[0], star[0]},
                              {all, star[0] | star[1], star[0] & star[1]}}, 26, maximum);
            }
        }
    }
};

int main(int argc, char **argv) {
    if (argc == 2 && string(argv[1]) == "unmarked") {
        Small<10> c;
        c.generate();
        c.unmarked_ten();
        return 0;
    }
    assert(argc == 1 || (argc == 2 && string(argv[1]) == "boundary"));
    if (argc == 1) Small<9>().run();
    Small<10>().run(argc == 2);
}
