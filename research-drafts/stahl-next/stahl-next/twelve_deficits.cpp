// Check twelve deficits subject to Eight-Omissions.md or Nine-Omissions.md.
// See Twelve-Deficits.md, Twelve-At-53.md, Twelve-Structure.md and Fifty-Seven.md.
// THIRTEEN_SLACK checks 13 losses with the old sign budget. See Thirteen-Deficits.md.
#include "loss_orbits.hpp"
#ifdef NDEBUG
#error Assertions are required
#endif
#ifdef RELAXED_TWELVE
constexpr int R = 11;
#else
constexpr int R = 12;
#endif
#include "loss_search.hpp"
#include "ten_spread.hpp"

#ifdef THIRTEEN_SLACK
constexpr int lossLimit = 13;
static_assert(R == 12, "Need the full sign budget 36");
#define ORIENTED_TWELVE
#else
constexpr int lossLimit = 12;
#endif

#ifdef THIRTEEN_SLACK
constexpr int omissionLimit = 9, oneDirection = 2;
#elif defined(ORIENTED_NINE)
// Complement the equality run of Fifty-Seven.md with the other
// maximum omissions, retaining the orientations in both parts.
#define ORIENTED_TWELVE
static_assert(R == 12, "ORIENTED_NINE is the equality pass");
constexpr int omissionLimit = 9, oneDirection = 2;
#elif defined(ORIENTED_TWELVE)
constexpr int omissionLimit = 12, oneDirection = 1;
#elif defined(STRUCTURAL_TWELVE)
constexpr int omissionLimit = 9, priceLimit = 168, oneDirection = 2;
#elif defined(NINE_OMISSIONS)
constexpr int omissionLimit = 9, priceLimit = 84, oneDirection = 2;
#else
constexpr int omissionLimit = 8, priceLimit = 60, oneDirection = 3;
#endif

using Signature = array<signed char, 32>;
Signature impact[6][64];
int blocksOfThree[15][3];
void site_signatures() {
    int pair[15], n = 0;
    for (int p = 0; p < 64; ++p)
        if (__builtin_popcount(p) == 2) pair[n++] = p;
    assert(n == 15);
    n = 0;
    for (int i = 0; i < 15; i++)
        for (int j = i + 1; j < 15; j++)
            for (int k = j + 1; k < 15; k++)
                if ((pair[i] | pair[j] | pair[k]) == 63) {
                    blocksOfThree[n][0] = 16 + i;
                    blocksOfThree[n][1] = 16 + j;
                    blocksOfThree[n++][2] = 16 + k;
                }
    assert(n == 15);
    for (int i = 0; i < 6; ++i)
        for (int x = 0; x < 64; ++x)
            for (int j = 0; j < 15; ++j) {
                int p = pair[j];
                if (p & (1 << i))
                    impact[i][x][16 + j] = __builtin_parity(x & ~p) ? -1 : 1;
                else
                    impact[i][x][j] = __builtin_parity(x & p) ? -1 : 1;
            }
}
Signature addSite(Signature a, int i, int x) {
    for (int k = 0; k < 32; ++k) a[k] += impact[i][x][k];
    return a;
}
bool eligible(const Signature &a, const Vec &counts) {
#if defined(STRUCTURAL_TWELVE) || defined(ORIENTED_TWELVE)
    (void)a;
    return *max_element(counts.begin(), counts.end()) <= omissionLimit;
#else
    int W = 0, S = 0;
    for (int i = 0; i < 15; ++i) W += abs(a[i]);
    if (W > priceLimit / 3) return false;
    for (auto row : blocksOfThree) {
        int u = a[row[0]], v = a[row[1]], w = a[row[2]];
        S += max(abs(v + w) - u, abs(v - w) + u);
    }
    int b = *max_element(counts.begin(), counts.end());
    if (omissionLimit == 8 && b == 8) return 3 * W + S == 36;
    return b <= omissionLimit && 3 * W + S <= priceLimit;
#endif
}

// For the equality case, try the edge capacities alone before generating
// signs at targets with many columns. Include all multiplicities.
namespace Support {
struct Site {
    int i, x, capacity;
};
vector<Site> edges;
int suffix[97];
Vec counts;
long long attempts, closed, leaves;
bool fillSites(int j, int left, Signature a) {
    if (!left) {
        ++leaves;
        return eligible(a, counts);
    }
    for (; j < int(edges.size()) && suffix[j] >= left; ++j) {
        const auto &e = edges[j];
        int limit = min({e.capacity, omissionLimit - counts[e.i], left});
        Signature b = a;
        int old = counts[e.i];
        for (int n = 1; n <= limit; ++n) {
            counts[e.i] = old + n;
            b = addSite(b, e.i, e.x);
            if (fillSites(j + 1, left - n, b)) return true;
        }
        counts[e.i] = old;
    }
    return false;
}
bool possible() {
    ++attempts;
    edges.clear();
    for (int i = 0; i < 6; ++i)
        for (int x : vertex[0]) {
            int t = abs(H[x] + H[x ^ (1 << i)]) / 2;
            if (t) edges.push_back({i, x, t});
        }
    suffix[edges.size()] = 0;
    for (int j = int(edges.size()) - 1; j >= 0; --j)
        suffix[j] = suffix[j + 1] + edges[j].capacity;
    counts = {};
    if (fillSites(0, lossLimit, {})) return true;
    ++closed;
    return false;
}
} // namespace Support

// At saturation the payment in a direction must equal its smallest
// upper cap across the sixteen opposite pairs.
int mag[6][16];
long long affordable, small, survivors;
#ifdef ORIENTED_TWELVE
// Keep both orientations. At each opposite pair, the even index
// denotes the larger cap. Report the global antipodal image of the
// list so the even index uses the end where T_i H is nonnegative.
int sites12[6][32];
void emit(const Signature &a, const Vec &counts) {
    int k = *max_element(counts.begin(), counts.end());
    if (k > omissionLimit || (R == 12 && omissionLimit == 12 && k < 10)) return;
    ++small;
    int W = 0, S = 0;
    for (int i = 0; i < 15; ++i) W += abs(a[i]);
    for (auto row : blocksOfThree) {
        int u = a[row[0]], v = a[row[1]], w = a[row[2]];
        S += max(abs(v + w) - u, abs(v - w) + u);
    }
#ifdef THIRTEEN_SLACK
    int count = 0;
    for (int n : counts) count += n;
    if (3 * W + S > 81 + 45 * (lossLimit - count)) return;
    ++survivors;
#endif
    cerr << k << " " << 3 * W + S << " " << W << " " << S;
    Signature check{};
    for (int i = 0; i < 6; ++i) {
        int t = 0;
        for (int j = 0; j < 32; ++j) {
            int x = vertex[0][j / 2];
            bool pos = H[x] + H[x ^ (1 << i)] >= 0;
            x ^= 63 * ((j % 2) ^ !pos);
            for (int z = 0; z < sites12[i][j]; ++z) {
                ++t;
                check = addSite(check, i, x);
                cerr << " " << (i * 64 + (x & ~(1 << i)));
            }
        }
        assert(t == counts[i]);
    }
    assert(check == a);
    cerr << '\n';
}
#endif

void inspect(const Signature &a, const Vec &counts) {
    ++affordable;
#ifdef ORIENTED_TWELVE
    emit(a, counts);
#else
    if (*max_element(counts.begin(), counts.end()) > omissionLimit) return;
    ++small;
#ifdef STRUCTURAL_TWELVE
    // Test every list with maximum omission at most nine, with no price cap.
    auto sorted = counts;
    sort(sorted.begin(), sorted.end());
    const Vec pattern = {0, 0, 1, 1, 1, 9};
    int W = 0, S = 0;
    for (int i = 0; i < 15; ++i) W += abs(a[i]);
    for (auto row : blocksOfThree) {
        int u = a[row[0]], v = a[row[1]], w = a[row[2]];
        S += max(abs(v + w) - u, abs(v - w) + u);
    }
    if (sorted != pattern || W != 36 || S != 60) {
#else
    if (eligible(a, counts)) {
#endif
        ++survivors;
        cerr << "survivor " << h << " " << room << " " << gapLimit;
        for (int b : counts) cerr << " " << b;
        cerr << endl;
    }
#endif
}
void saturated(int d, const Edges &D) {
    int paymentSum = 0;
    Vec counts{};
    Signature a{};
    for (int i = 0; i < 6; ++i) {
        int low = -100, high = 100;
        for (int j = 0; j < 16; ++j) {
            int v = int(D[i] >> (4 * j) & 15), r = mag[i][j];
            low = max(low, v - r);
            high = min(high, v + r);
            if (low > high) return;
        }
        paymentSum += high;
        for (int j = 0; j < 16; ++j) {
            int v = int(D[i] >> (4 * j) & 15) + mag[i][j] - high;
            assert(v >= 0 && v % 2 == 0);
#ifdef ORIENTED_TWELVE
            sites12[i][2 * j] = v / 2;
            sites12[i][2 * j + 1] = 0;
#endif
            counts[i] += v / 2;
            for (int t = 0; t < v / 2; ++t) a = addSite(a, i, vertex[0][j]);
        }
    }
    if (paymentSum != d + 3) return;
    int total = 0;
    for (int b : counts) total += b;
    assert(total == lossLimit);
    inspect(a, counts);
}

// With smaller sign budget, scan every reduction of total price
// at most lossLimit. Any componentwise lower bound must itself
// respect the omission bound on the chosen matching.
struct Reductions {
    array<array<int, 32>, 6> offsets{};
    Vec counts{};
    void visit(int i, int units, int loss, Signature a) {
        if (i == 6) {
            if (units) return;
#ifdef ORIENTED_TWELVE
            assert(10 <= loss && loss <= lossLimit);
#else
            assert(loss == lossLimit);
#endif
            inspect(a, counts);
            return;
        }
        for (int r = 0; r <= min({units, omissionLimit, lossLimit - loss}); ++r) {
            int add = 0;
            Signature b = a;
            for (int j = 0; j < 32; ++j) {
                int q = r - offsets[i][j];
#ifdef ORIENTED_TWELVE
                sites12[i][j] = max(q, 0);
#endif
                if (q <= 0) continue;
                add += q;
                for (int z = 0; z < q; ++z) b = addSite(b, i, vertex[0][j / 2]);
            }
            if (add > omissionLimit || loss + add > lossLimit) break;
            counts[i] = add;
            visit(i + 1, units - r, loss + add, b);
        }
    }
};
void relaxed(int d, const Edges &D) {
    int freq[6][64]{};
    Vec top{}, next{};
    int need = 3 - d;
    for (int i = 0; i < 6; ++i) {
        for (int j = 0; j < 16; ++j) {
            int v = int(D[i] >> (4 * j) & 15) - 1 + 32, r = mag[i][j];
            ++freq[i][v + r];
            ++freq[i][v - r];
            top[i] = max(top[i], v + r);
        }
        need += top[i] - 32;
        next[i] = freq[i][top[i]];
    }
    assert(need > 0 && need % 2 == 0);
    int paid = 0;
    Vec atTop = top;
    for (int t = need; t > 0; t -= 2) {
        int i = min_element(next.begin(), next.end()) - next.begin();
        paid += next[i];
        if (paid > lossLimit) return;
        top[i] -= 2;
        next[i] += freq[i][top[i]];
    }
    Reductions test;
    for (int i = 0; i < 6; ++i)
        for (int j = 0; j < 16; ++j) {
            int v = int(D[i] >> (4 * j) & 15) - 1 + 32, r = mag[i][j];
            assert((atTop[i] - v - r) % 2 == 0);
            test.offsets[i][2 * j] = (atTop[i] - v - r) / 2;
            test.offsets[i][2 * j + 1] = (atTop[i] - v + r) / 2;
        }
    test.visit(0, need / 2, 0, {});
}
void losses(int d, const Edges &D) {
    ++expanded;
    if (R == lossLimit)
        saturated(d, D);
    else
        relaxed(d, D);
}
void complete(int d) {
    ++exact;
    if (!Spread::use<lossLimit>(d)) expand(0, d, 0, Edges{});
}
// One contiguous range per cost and gap. Leave large ranges for the last-term lookup.
void order12() {
    struct Range {
        int first, end, sz;
    };
    vector<Range> order;
    for (int i = 0; i < (int)atoms.size();) {
        int j = i + 1, n = 1;
        while (j < (int)atoms.size() && atoms[i].c == atoms[j].c &&
               atoms[i].gap == atoms[j].gap) {
            n += atoms[j].id != atoms[j - 1].id;
            ++j;
        }
        order.push_back({i, j, n});
        i = j;
    }
    stable_sort(order.begin(), order.end(),
                [](const Range &a, const Range &b) { return a.sz < b.sz; });
    vector<Atom> z;
    z.reserve(atoms.size());
    for (auto &a : order) z.insert(z.end(), atoms.begin() + a.first, atoms.begin() + a.end);
    atoms.swap(z);
}
vector<int> possible12[maximum + 1], seen12[maximum + 1];
// Store all usable first blocks for an exact cost and gap, separately tracking a one-term finish.
struct Plan12 {
    vector<int> next;
    int terminal = -1;
};
vector<int> cpindex[maximum + 1];
vector<Plan12> plans;
int makeplan(int left, int slack) {
    int &v = cpindex[left][slack];
    if (v >= 0) return v;
    v = plans.size();
    plans.emplace_back();
    auto &z = plans.back();
    for (int i = 0; i <= possible12[left][slack]; ++i) {
        auto &p = blocks[i];
        if (p.c == left && p.gap == slack) z.terminal = i;
        if (p.c > left - 2 || p.gap > slack || possible12[left - p.c][slack - p.gap] < i)
            continue;
        z.next.push_back(i);
    }
    return v;
}
// possible12[c][g] is the largest possible first block of a sorted sequence of this cost and gap.
void exact12() {
    plans.clear();
    for (int k = 0; k <= room; k++) {
        possible12[k].assign(gapLimit + 1, -1);
        cpindex[k].assign(gapLimit + 1, -1);
        seen12[k].clear();
    }
    possible12[0][0] = blocks.size();
    seen12[0].push_back(0);
    for (int i = (int)blocks.size() - 1; i >= 0; --i) {
        const auto &a = blocks[i];
        for (int k = a.c; k <= room; ++k) {
            for (int z : seen12[k - a.c]) {
                int u = z + a.gap;
                if (u > gapLimit || possible12[k][u] >= 0) continue;
                possible12[k][u] = i;
                seen12[k].push_back(u);
            }
        }
    }
}
void walk(int d, int start, int left, int slack, Code rem, const Qvec &q) {
    ++nodes;
    if (nodes % 500000000 == 0)
        cout << nodes << " nodes " << exact << " hits " << expanded << " expanded" << endl;
    if (start >= int(groups.size())) return;
    const int first = groups[start].block, last = possible12[left][slack];
    if (first > last || norm(q) > maxnorm[left]) return;
    int key = makeplan(left, slack);
    if (plans[key].terminal >= first)
        for (int k = head[bucket(rem)]; k >= 0; k = sibling[k]) {
            if (k < start || atoms[groups[k].first].id != rem || payment(k) != q) continue;
            auto &a = atoms[groups[k].first];
            if (a.c == left && a.gap == slack) {
                chosen[d] = k;
                complete(d + 1);
            }
        }
    if (plans[key].next.empty() || plans[key].next.back() < first) return;
    int l = plans[key].next.size();
    int lo = lower_bound(plans[key].next.begin(), plans[key].next.end(), first) -
             plans[key].next.begin();
    for (int ii = lo; ii < l; ++ii) {
        auto &p = blocks[plans[key].next[ii]];
        for (int k = max(p.first, start); k < p.end; ++k)
            if (keep(d, k, p)) {
                chosen[d] = k;
                walk(d + 1, k, left - p.c, slack - p.gap, rem - atoms[groups[k].first].id,
                     minusQ(q, payment(k)));
            }
    }
}

// Vary the magnitudes without changing the sign. left ignores the
// nonnegative change in J and the entire boundary term.
int u[32];
void magnitude(int start, int left, int t) {
    int total = 0;
    for (int x : vertex[0])
        for (int i = 0; i < 6; ++i) total += abs(H[x] + H[x ^ (1 << i)]);
    assert(total % 4 == 0);
    room = budget - total / 4;
    // If just one direction has nonzero averages, use the required slack.
    // The slack runs already save one unit.
    int active = 0;
    for (int i = 0; i < 6; ++i) {
        bool used = false;
        for (int j = 0; j < 16; ++j) {
            int x = vertex[0][j];
            mag[i][j] = abs(H[x] + H[x ^ (1 << i)]) / 2;
            used |= mag[i][j] > 0;
        }
        active += used;
    }
    if (R < lossLimit && active == 1) room -= oneDirection - 1;
    int score = 0;
    Code rem = 0;
    Vec a{}, b{};
    for (int x = 0; x < 32; ++x) {
        score += qh[x] * H[x];
        rem += weight[x] * H[x];
        auto &v = __builtin_parity(x) ? b : a;
        for (int j = 0; j < 6; ++j) v[j] += H[x] * sign(x, j);
    }
    gapLimit = room * A - score;
    assert(gapLimit <= left);
    if (gapLimit >= 0 && room >= 2) {
        assert(t <= 3);
        ++number[t];
#if defined(THIRTEEN_SLACK)
        {
#elif defined(ORIENTED_TWELVE) && !defined(ORIENTED_NINE)
        // At equality at least ten losses in one direction require
        // total capacity at least ten there. The slack pass is unrestricted.
        int cap = 0;
        for (auto &row : mag) {
            int s = 0;
            for (int m : row) s += m;
            cap = max(cap, s);
        }
        if (R != 12 || cap >= 10) {
#else
        if (R != 12 || gapLimit <= 6400 || Support::possible()) {
#endif
            for (int x = 0; x < 32; ++x) qH[x] = entry(x, H[x], a, b);
            columns();
            order12();
            prepare();
            exact12();
            sym[0].clear();
            if (t == 0 && atoms.size() >= 500)
                for (int i = 0; i < 2 * int(Orbit::maps.size()); ++i)
                    if (Orbit::transform(h, i) == h) sym[0].push_back(i);
            for (int c = room; c >= 2 && A * c >= score; --c) {
                walk(0, 0, c, A * c - score, rem, qH);
                if (R == lossLimit) break;
            }
        }
    }
    // Continue also through failed intermediate tests.
    for (int x = start; x < 32; ++x)
        if (2 * u[x] <= left) {
            int y = 63 - x, step = 2 * at(h, x);
            H[x] += step;
            H[y] -= step;
            magnitude(x, left - 2 * u[x], t + 1);
            H[x] -= step;
            H[y] += step;
        }
}

int main() {
    init();
    Orbit::build();
    indices();
    pack();
    site_signatures();
    auto signs = Signs::targets();
    int done = 0;
    for (auto [w, z] : signs) {
        h = w;
        A = 1024 + z;
        qh = image(h);
        for (int x = 0; x < 64; ++x) H[x] = at(h, x);
        int gap = A * (budget - (40 - cost(h)));
        for (int x = 0; x < 32; ++x) {
            gap -= H[x] * qh[x];
            u[x] = 32 * budget;
            for (int i = 0; i < 6; ++i)
                u[x] += (16 - R) * H[x] * sign(x, i) *
                        (linear[0][half(h, 0)][i] + linear[1][half(h, 1)][i]);
            assert(u[x] > 0);
        }
        int least = *min_element(begin(u), end(u));
        assert(gap >= 0 && gap < 64 * least);
        magnitude(0, gap, 0);
        if (++done % 1000 == 0 || done + 1 >= int(signs.size()))
            cout << done << " orbits, " << nodes << " nodes, " << exact << " sums, " << expanded
                 << " allocations" << endl;
    }
    assert(done == (R == 11 ? 12400 : 33888));
    for (int i = 0; i < 4; ++i) cout << i << " increments: " << number[i] << " targets\n";
    cout << Support::attempts << " support tests, " << Support::closed << " closed, "
         << Support::leaves << " lists\n";
    cout << generated << " columns, " << retained << " after norm test\n";
    cout << Spread::large << " sums using spread, " << Spread::pruned << " prefixes pruned\n";
#ifdef THIRTEEN_SLACK
    cout << affordable << " reductions, " << small << " within bound, " << survivors
         << " passing the price test" << endl;
    assert(!survivors);
#elif defined(ORIENTED_TWELVE)
    cout << affordable << " reductions, " << small << " reported" << endl;
#else
    cout << affordable << " reductions, " << small << " within bound, " << survivors
         << " survivors" << endl;
    assert(!survivors);
#endif
}
