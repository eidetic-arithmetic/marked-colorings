// Unmarked five-sets on twelve points. See Cube-Extension.md and Seventeen-On-Cube.md.
// -DPROVE_82 also reads the final integer prices from standard input. See Eighty-Two.md.
// GNU C++17 with assertions enabled. -DPROVE_79 uses Simultaneous-Pairings.md and Cube-Prices.md.
#ifdef NDEBUG
#error Assertions are part of the proof.
#endif
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;

#ifdef CUBE_LIBRARY_90
#define PROVE_79
constexpr int limit = 20, target = 90;
#elif defined(PROVE_82)
#define PROVE_79
constexpr int limit = 18, target = 82;
#elif defined(PROVE_79)
constexpr int limit = 18, target = 79;
#else
constexpr int limit = 17, target = 75;
#endif
int pop(int x) { return __builtin_popcount(x); }
using Off = bitset<600>;
using On = bitset<192>;
struct Edge { int x, y; Off disjoint; };
vector<int> off_sites, on_sites;
vector<Edge> edges;
Off neighbors[600], active[15];

struct Matching { On on; Off off; };
vector<Matching> matchings;
void build_matchings(int left, const Matching &m) {
    if (!left) {
        assert(m.on.count() + m.off.count() == 192);
        matchings.push_back(m);
        return;
    }
    int i = left & -left;
    left -= i;
    for (int y = left; y; y &= y-1) {
        int j = y & -y, pair = i | j;
        Matching r = m;
        for (int a = 0; a < 192; ++a)
            if ((pair & on_sites[a]) == pair) r.on.reset(a);
        for (int a = 0; a < 600; ++a)
            if ((pair & off_sites[a]) == pair) r.off.reset(a);
        build_matchings(left-j, r);
    }
}

// Label indices 0,...,5 in cyclic order, then empty and full.
constexpr int palette[] = {1, 3, 2, 6, 4, 5, 0, 7};
int label[64], row[15], pairs[15], triples[10];
pair<int,int> incident[10][6];
int cost[1<<18][8], least[1<<18];
long long odd_count[limit + 1], complete[limit + 1], empty_count[limit + 1], swaps[limit + 1],
    alternate[limit + 1];
long long branches[11], depth_count[limit + 1], balance_cut[limit + 1];

// Entries 0..14 store the two-sign sums w, 16..30 the four-sign sums q.
using Balance = array<signed char, 32>;
Balance impact[192];
int partitions[15][3];
void setup_balance() {
    int r = 0;
    for (int i = 0; i < 15; ++i)
        for (int j = i + 1; j < 15; ++j)
            for (int k = j + 1; k < 15; ++k)
                if ((pairs[i] | pairs[j] | pairs[k]) == 63) {
                    partitions[r][0] = i;
                    partitions[r][1] = j;
                    partitions[r++][2] = k;
                }
    assert(r == 15);
    for (int t = 0; t < 192; ++t)
        for (int i = 0; i < 15; ++i) {
            int p = pairs[i], x = edges[t].x, d = x ^ edges[t].y;
            if (!(d & p))
                impact[t][i] = (pop(p & x) % 2) ? -1 : 1;
            else
                impact[t][i + 16] = (pop(x & ~p) % 2) ? -1 : 1;
        }
}
void plus_balance(Balance &x, const Balance &y) {
    for (int j = 0; j < 32; ++j) x[j] += y[j];
}
int pair_sum(const Balance &f) {
    int w = 0;
    for (int i = 0; i < 15; ++i) w += abs(f[i]);
    return w;
}
int triple_sum(const Balance &f) {
    int s = 0;
    for (auto &p : partitions) {
        int a = f[p[0] + 16], b = f[p[1] + 16], c = f[p[2] + 16];
        s += max(abs(b + c) - a, abs(b - c) + a);
    }
    return s;
}

void setup() {
    for (int s = 0; s < 4096; ++s)
        if (pop(s) == 5 && (s & (s>>1) & 0x555)) off_sites.push_back(s);
    assert(off_sites.size() == 600);
    for (int i = 0; i < 600; ++i) for (int j = 0; j < 600; ++j)
        if (!(off_sites[i] & off_sites[j])) neighbors[i].set(j);

    for (int x = 0; x < 64; ++x) for (int k = 0; k < 6; ++k) if (!(x>>k & 1)) {
        int s = 0;
        for (int j = 0; j < 6; ++j) if (j != k)
            s |= 1 << (2*j + (x>>j & 1));
        on_sites.push_back(s);
        Edge e{x, x | (1<<k), {}};
        for (int i = 0; i < 600; ++i)
            if (!(s & off_sites[i])) e.disjoint.set(i);
        assert(e.disjoint.count() == 10);
        edges.push_back(e);
    }
    assert(edges.size() == 192);
    Matching all;
    all.on.set();
    all.off.set();
    build_matchings(4095, all);
    assert(matchings.size() == 10395);

    int np = 0, nt = 0;
    for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j) {
        int p = (1<<i) | (1<<j);
        // Off-cube vertices becoming transversal after re-pairing i,j.
        for (int k = 0; k < 600; ++k) {
            int x = off_sites[k], a = x>>(2*i) & 3, b = x>>(2*j) & 3;
            if (pop(x & (x>>1) & 0x555) == 1 &&
                ((a == 0 && b == 3) || (a == 3 && b == 0))) active[np].set(k);
        }
        pairs[np++] = p;
        if (i) triples[nt++] = p+1;
    }
    assert(np == 15 && nt == 10);
    for (int i = 0; i < 10; ++i) {
        int n = 0;
        for (int j = 0; j < 15; ++j) {
            int r = triples[i] & pairs[j];
            if (!r || r == pairs[j]) incident[i][n++] = {j, r ? 0 : 3};
        }
        assert(n == 6);
    }
    for (int c = 0; c < (1<<18); ++c) {
        for (int i = 0; i < 8; ++i) for (int j = 0; j < 6; ++j) {
            int lost = !(palette[i] & palette[j]);
            lost += (palette[i] | palette[j]) == 7;
            cost[c][i] += (c>>(3*j) & 7)*lost;
        }
        least[c] = *min_element(cost[c], cost[c]+8);
    }
}

// Keep the h largest positive entries.
void retain(int *top, int h, int v) {
    for (int i = 0; i < h && v > 0; ++i)
        if (v > top[i]) swap(v, top[i]);
}

// Pack additional obstructions by recording reasons for a forced
// singleton assignment. Only the ancestors of an actual conflict
// are consumed. Restart from the original lists each time.
void pack_chains(Off left, const Off blocked[3], vector<Off> &pieces) {
    while (left.any()) {
        int colors[600]{}, queue[600], n = 0, cause[600][3]{};
        for (int t = left._Find_first(); t < 600; t = left._Find_next(t)) {
            for (int j = 0; j < 3; ++j)
                if (!blocked[j][t]) colors[t] |= 1<<j;
            assert(colors[t]);
            if (pop(colors[t]) == 1) queue[n++] = t;
        }
        int end = -1;
        for (int i = 0; i < n && end < 0; ++i) {
            int t = queue[i], m = colors[t];
            assert(pop(m) == 1);
            Off nbr = neighbors[t] & left;
            for (int x = nbr._Find_first(); x < 600; x = nbr._Find_next(x)) {
                if (!(colors[x] & m)) continue;
                cause[x][__builtin_ctz(m)] = t+1;
                colors[x] ^= m;
                if (!colors[x]) { end = x; break; }
                if (pop(colors[x]) == 1) queue[n++] = x;
            }
        }
        if (end < 0) break;
        Off piece;
        piece.set(end);
        left.reset(end);
        queue[0] = end;
        n = 1;
        for (int i = 0; i < n; ++i)
            for (int x : cause[queue[i]]) if (x && left[x-1]) {
                left.reset(x-1);
                piece.set(x-1);
                queue[n++] = x-1;
            }
        pieces.push_back(piece);
    }
}

// Cache the forced misses and forbidden outside colors contributed by
// the twelve edges at one antipodal pair of even vertices.
struct Block {
    Off blocked[3];
    On absent;
    Balance balance{};
    void add(int t) {
        auto &e = edges[t];
        int mask = palette[label[e.x]] & palette[label[e.y]];
        if (!mask) {
            absent.set(t);
            plus_balance(balance, impact[t]);
        }
        if (pop(mask) == 1) blocked[__builtin_ctz(mask)] |= e.disjoint;
    }
    Block operator+(const Block &other) const {
        Block b = *this;
        for (int i = 0; i < 3; ++i) b.blocked[i] |= other.blocked[i];
        b.absent |= other.absent;
        plus_balance(b.balance,other.balance);
        return b;
    }
};
int at[64][6];
Block masks[64][8];
void table() {
    for (int v = 0; v < 64; ++v) if (v == 0 || pop(v) == 2) {
        for (int i = 0; i < 8; ++i) {
            label[v] = i;
            label[63-v] = i < 6 ? (i+3)%6 : 13-i;
            Block &b = masks[v][i];
            b = {};
            for (int j = 0; j < 6; ++j) {
                b.add(at[v][j]);
                b.add(at[63-v][j]);
            }
        }
    }
}

#include "cube_prices.hpp"

On deleted, confirmed;
void check(int c, const Block *cache = nullptr);
bool test_order(int c, const Block *cache) {
    assert(10 <= c && c <= limit);
    int h = limit-c;
    Off blocked[3]{};
    int forced[192], nf = 0, missing[192], nm = 0;
    if (cache) {
        assert(deleted.none() && cache->absent.count() == unsigned(c));
        for (int i = 0; i < 3; ++i) blocked[i] = cache->blocked[i];
        for (int t = cache->absent._Find_first(); t < 192; t = cache->absent._Find_next(t))
            missing[nm++] = t;
    } else {
        for (int t = 0; t < 192; ++t) {
            auto &e = edges[t];
            int m = palette[label[e.x]] & palette[label[e.y]];
            if (!m || deleted[t]) missing[nm++] = t;
            else if (pop(m) == 1) {
                blocked[__builtin_ctz(m)] |= e.disjoint;
                forced[nf++] = t;
            }
        }
    }
    assert(nm == c);
#ifdef PROVE_79
    Balance f{};
    if (cache)
        f = cache->balance;
    else
        for (int i = 0; i < nm; ++i) plus_balance(f, impact[missing[i]]);
    // 12 A <= cap - 54 r, where A counts losses containing
    // exactly one full pair, and r is the number still missing on the cube.
    int cap = 24 * (target - 1) - 69 * c - triple_sum(f);
    int slack = cap - 30 * c - 3 * pair_sum(f);
    if (slack < 0) {
        ++balance_cut[c];
        return true;
    }
    h = min(h, slack / 54);
#else
    constexpr int cap = 1000000; // Disable the new tests in the charge-17 replay.
#endif
    Off isolated = blocked[0] & blocked[1] & blocked[2];
    int k = isolated.count(), first[300], second[300], np = 0;
    if (k + c - 9*h >= target || 12*k - 66*h > cap) return true;

    // Pack disjoint pairs of vertices with the same sole possible color.
    Off used = isolated, single[3];
    for (int j = 0; j < 3; ++j) {
        single[j] = blocked[(j+1)%3] & blocked[(j+2)%3] & ~blocked[j];
        Off left = single[j];
        while (left.any()) {
            int i = left._Find_first();
            left.reset(i);
            Off nbr = neighbors[i] & left;
            if (nbr.none()) continue;
            int z = nbr._Find_first();
            left.reset(z);
            used.set(i);
            used.set(z);
            first[np] = i;
            second[np++] = z;
        }
    }
    if (k + np + c - 9*h >= target || 12*(k+np) - 66*h > cap) return true;
    int bound = k + np + c, paid = 12 * (k + np);
    if (cache && h)
        for (int t = 0; t < 192; ++t) {
            auto &e = edges[t];
            if (pop(palette[label[e.x]] & palette[label[e.y]]) == 1) forced[nf++] = t;
        }
    if (h) {
        int top[limit + 1]{}, heavy[limit + 1]{};
        for (int i = 0; i < nf; ++i) {
            if (confirmed[forced[i]]) continue;
            int d = (edges[forced[i]].disjoint & used).count();
            retain(top, h, d - 1);
            retain(heavy, h, 12 * d - 54);
        }
        for (int i = 0; i < h; ++i) {
            bound -= top[i];
            paid -= heavy[i];
        }
        if (bound >= target || paid > cap) return true;
    }

    // Both alternative pairings on each two coordinates.
    ++swaps[c];
    int deficit = 0;
    for (int l = 0; l < 15; ++l) {
        int counts[2]{}, p = pairs[l];
        for (int i = 0; i < nm; ++i) {
            auto &e = edges[missing[i]];
            if (!((e.x ^ e.y) & p)) ++counts[pop(e.x & p) & 1];
        }
        int r = max(counts[0], counts[1]) - int((isolated & active[l]).count());
        for (int i = 0; i < np && r > 0; ++i)
            r -= active[l][first[i]] || active[l][second[i]];
        deficit += max(0,r);
    }
    bound += (deficit+1)/2;
    paid += 12*((deficit+1)/2);
    if (bound >= target || paid > cap) return true;

    // Extend the packing. Each available color at the central vertex
    // needs a distinct neighbor whose only possible color it is.
    ++alternate[c];
    vector<Off> pieces;
    for (int t = 0; t < 600; ++t) if (!used[t]) {
        Off a;
        a.set(t);
        bool ok = true;
        for (int j = 0; j < 3; ++j) if (!blocked[j][t]) {
            Off choices = single[j] & ~used & neighbors[t];
            if (choices.none()) { ok = false; break; }
            a.set(choices._Find_first());
        }
        if (ok) {
            used |= a;
            pieces.push_back(a);
        }
    }

    pack_chains(~used, blocked, pieces);

    // Charge each color exclusion equally to all its witnesses in
    // twelfths. An exclusion with more than h witnesses is permanent.
    Off all = used;
    for (const auto &p : pieces) all |= p;
    int nbr[192][10], rate[192][10], penalty = 0;
    On candidates;
    if (h) {
        unsigned char count[3][600]{};
        Off permanent[3];
        int color[192], top[limit+1]{};
        for (int i = 0; i < nf; ++i) {
            int t = forced[i];
            auto &e = edges[t];
            color[t] = __builtin_ctz(palette[label[e.x]] & palette[label[e.y]]);
            int j = 0;
            for (int a = e.disjoint._Find_first(); a < 600; a = e.disjoint._Find_next(a)) {
                assert(j < 10);
                nbr[t][j++] = a;
                ++count[color[t]][a];
                if (confirmed[t]) permanent[color[t]].set(a);
            }
            assert(j == 10);
        }
        for (int i = 0; i < nf; ++i) {
            int t = forced[i], total = 0;
            for (int j = 0; j < 10; ++j) {
                int a = nbr[t][j], d = count[color[t]][a];
                assert(1 <= d && d <= 4);
                rate[t][j] = all[a] && !permanent[color[t]][a] && d <= h ? 12/d : 0;
                total += rate[t][j];
            }
            retain(top, h, total-12);
            if (total > 12) candidates.set(t);
        }
        for (int i = 0; i < h; ++i) penalty += top[i];
    }
    int base = k+np+c+int(pieces.size());
    if (12*(base-target+1) > penalty) return true;

    if (deleted.none() && h >= 3)
        for (const auto &pr : prices)
            if (pr.reject(deleted)) {
                ++priced;
                return true;
            }

    // A second matching pays for its entire cube. Keep only pieces
    // wholly outside that cube. Only positive penalties can matter.
    On branch, absent;
    for (int i = 0; i < c; ++i) absent.set(missing[i]);
    branch.set();
    for (const auto &m : matchings) {
        int v = c + int((absent & ~m.on).count());
        Off u = isolated & ~m.off;
        v += u.count();
        if (v+np+int(pieces.size()) < target) continue;
        for (int i = 0; i < np; ++i) if (!m.off[first[i]] && !m.off[second[i]]) {
            u.set(first[i]);
            u.set(second[i]);
            ++v;
        }
        if (v+int(pieces.size()) < target) continue;
        for (const auto &p : pieces) if ((p & m.off).none()) {
            u |= p;
            ++v;
        }
        if (v < target) continue;
        int budget = 12*(v-target+1);
        if (budget > penalty) return true;
        int top[limit+1]{};
        On current;
        for (int t = candidates._Find_first(); t < 192; t = candidates._Find_next(t)) {
            int d = -12*(1+int(!m.on[t]));
            for (int j = 0; j < 10; ++j) d += int(u[nbr[t][j]]) * rate[t][j];
            if (d*h >= budget) current.set(t);
            retain(top, h, d);
        }
        for (int i = 0; i < h; ++i) budget -= top[i];
        if (budget > 0) return true;
        if (h == 1) branch &= current;
        else if (current.count() < branch.count()) branch = current;
        if (branch.none()) return true;
        if (branch.count() == 1) break;
    }

    if (!h || branch.none() || branch.count() == 192) return false;
    On base_confirmed = confirmed;
    for (int t = branch._Find_first(); t < 192; t = branch._Find_next(t)) {
        assert(!deleted[t] && !confirmed[t]);
        deleted.set(t);
        check(c+1);
        deleted.reset(t);
#ifdef PROVE_79
        // Partition the alternatives by their first omitted witness.
        confirmed.set(t);
#endif
    }
    confirmed = base_confirmed;
    return true;
}

#ifndef CUBE_LIBRARY_90
#ifdef PROVE_82
#include "cube_82.hpp"
#else
// Greedy pieces can depend on the order of the ground points.
// Change coordinates and retry only when a packing leaves no branch.
long long retries[limit + 1], attempts, unresolved;
void check(int c, const Block *cache) {
#ifndef PROVE_79
    ++depth_count[deleted.count()];
    assert(test_order(c, cache));
#else
    if (++depth_count[deleted.count()] % 1000000 == 0 && deleted.none())
        cerr << "progress " << depth_count[0] << " priced " << priced << " retries " << attempts << endl;
    if (test_order(c, cache)) return;
    ++retries[c];
    int saved[64];
    copy(label, label + 64, saved);
    On old = deleted, prior = confirmed;
    int p[6] = {0, 1, 2, 3, 4, 5};
    for (int it = 0; it < 256; ++it) {
        ++attempts;
        int shift = it ? (37 * it + 16) % 64 : 16;
        if (it && it % 8 == 0) {
            for (int j = 0; j < 23; ++j) next_permutation(p, p + 6);
        }
        int image[64];
        for (int x = 0; x < 64; ++x) {
            int y = shift;
            for (int j = 0; j < 6; ++j)
                if ((x >> j) & 1) y ^= 1 << p[j];
            image[x] = y;
            label[y] = saved[x];
        }
        deleted.reset();
        confirmed.reset();
        for (int t = prior._Find_first(); t < 192; t = prior._Find_next(t)) {
            const auto &e = edges[t];
            confirmed.set(at[image[e.x]][p[__builtin_ctz(e.x ^ e.y)]]);
        }
        for (int t = old._Find_first(); t < 192; t = old._Find_next(t)) {
            const Edge &e = edges[t];
            int i = __builtin_ctz(e.x ^ e.y);
            deleted.set(at[image[e.x]][p[i]]);
        }
        if (test_order(c, nullptr)) {
            copy(saved, saved + 64, label);
            deleted = old;
            confirmed = prior;
            return;
        }
    }
    cerr << "Unresolved cost " << c << " after " << depth_count[0] << " assignments\n";
    for (int x : saved) cerr << x;
    cerr << " " << old << endl;
    copy(saved, saved + 64, label);
    deleted = old;
    confirmed = prior;
    ++unresolved;
#endif
}

#endif // PROVE_82

// Restore a possible second empty palette after reversing the
// single-empty reduction. Even vertices need no special role here.
long long second_empty = 0;
void extra_empty(int c) {
    if (c+2 > limit) return;
    for (int x = 0; x < 64; ++x) {
        int y = 63-x;
        if (label[x] >= 6) continue;
        int a = label[x], b = label[y], d = c;
        for (int k = 0; k < 6; ++k) {
            int i = 1<<k;
            int t = palette[label[x^i]], u = palette[label[y^i]];
            d += 1 + !u - !(palette[a] & t) - !(palette[b] & u);
        }
        if (d > limit) continue;
        assert(d >= 17);
        label[x] = 6;
        label[y] = 7;
        ++second_empty;
        check(d);
        label[x] = a;
        label[y] = b;
    }
}

void extend(int n, int c, bool has_empty, const Block &b) {
    if (n == 15) {
        ++complete[c];
        if (has_empty) {
            ++empty_count[c];
            assert(c >= 15);
            extra_empty(c);
        }
        check(c, &b);
        return;
    }
    int p = pairs[n];
    for (int i = 0; i < 8; ++i) {
        int d = c + cost[row[n]][i] - least[row[n]];
        if (d > limit) continue;
        label[p] = i;
        label[63-p] = i < 6 ? (i+3)%6 : 13-i;
        extend(n+1, d, has_empty || i >= 6, b + masks[p][i]);
    }
}

vector<array<int,10>> stabilizer;
void build_permutations() {
    stabilizer.clear();
    array<int,6> perm{0,1,2,3,4,5};
    do {
        bool allowed = true;
        for (int k = 0; k < 6; ++k)
            if (label[1<<k] != label[1<<perm[k]]) allowed = false;
        if (!allowed) continue;
        array<int,10> image{};
        for (int j = 0; j < 10; ++j) for (int i = 0; i < 6; ++i)
            if (triples[j]>>i & 1) image[j] |= 1<<perm[i];
        stabilizer.push_back(image);
    } while (next_permutation(perm.begin(), perm.end()));
}
bool canonical() {
    for (const auto &image : stabilizer) for (int j = 0; j < 10; ++j) {
        int a = label[triples[j]], b = label[image[j]];
        if (a > b) return false;
        if (a < b) break;
    }
    return true;
}

// Try a new origin at every even vertex and all permutations
// of the three colors. The singleton labels are sorted first.
// The stabilizer above then lists every tie-breaking order.
int R, S;
bool full_canonical() {
    if (!canonical()) return false;
    for (int v = 0; v < 64; ++v) if (!(pop(v) & 1))
        for (int sign : {1,-1}) for (int rot : {6,8,10}) {
            int a[6], r = 0, s = 0;
            bool possible = true;
            for (int j = 0; j < 6; ++j) {
                a[j] = (rot + sign*label[v^(1<<j)]) % 6;
                if (a[j] > 2) { possible = false; break; }
                r += a[j] == 2;
                s += a[j] == 0;
            }
            if (!possible || r < s) continue;
            if (make_pair(r,s) < make_pair(R,S)) return false;
            if (r != R || s != S) continue;
            int order[6], n = 0;
            for (int i = 0; i < 3; ++i) for (int j = 0; j < 6; ++j)
                if (a[j] == i) order[n++] = 1<<j;
            assert(n == 6);
            for (const auto &perm : stabilizer) for (int j = 0; j < 10; ++j) {
                int u = v;
                for (int t = perm[j]; t; t &= t-1) u ^= order[__builtin_ctz(t)];
                int b = (rot + sign*label[u]) % 6, x = label[triples[j]];
                if (b < x) return false;
                if (b > x) break;
            }
        }
    return true;
}

bool each_one;
int price(int r) { return each_one ? max(1, least[r]) : least[r]; }
void search(int n, int c) {
    ++branches[n];
    if (n == 10) {
        if (each_one) {
            if (!canonical()) return;
            for (auto k : row) if (!least[k]) return;
            table();
            label[0] = 1;
            label[63] = 4;
            ++odd_count[c];
            extend(0, c, false, masks[0][1]);
        } else {
            if (!full_canonical()) return;
            ++odd_count[c];
            table();
            int root = 0;
            for (int j = 0; j < 6; ++j) root += 1 << (3*label[1<<j]);
            assert(least[root] == 0);
            for (int i = 0; i < 8; ++i) {
                int cp = c + cost[root][i];
                if (cp > limit) continue;
                label[0] = i;
                label[63] = i < 6 ? (i+3)%6 : 13-i;
                extend(0, cp, i >= 6, masks[0][i]);
            }
        }
        return;
    }
    int t = triples[n];
    for (int i = 0; i < 6; ++i) {
        label[t] = i;
        label[63-t] = (i+3)%6;
        int d = c;
        for (auto [k,h] : incident[n]) {
            d -= price(row[k]);
            row[k] += 1 << (3*((i+h)%6));
            d += price(row[k]);
        }
        if (d <= limit) search(n+1, d);
        for (auto [k,h] : incident[n]) row[k] -= 1 << (3*((i+h)%6));
    }
}

int main() {
    setup();
    setup_balance();
#ifdef PROVE_79
#ifdef PROVE_82
    read_price_stream(cin);
    prices.swap(final_prices);
    assert(final_prices.size() == 720);
#endif
    read_prices("cube_prices.txt");
#ifdef TEST_PRICES
    const char *word = "1111110011000055111111001100005522333344334444442233334433444444";
    for (int i = 0; i < 64; ++i) label[i] = word[i] - '0';
    for (int i = 0; i < 64; ++i)
        assert((palette[label[i]] ^ palette[label[63-i]]) == 7);
    const auto &pr = prices.at(0);
    long long value = pr.constant;
    int misses = 0;
    for (int t = 0; t < 192; ++t) {
        auto &e = edges[t];
        int mask = palette[label[e.x]] & palette[label[e.y]];
        misses += !mask;
        value += pr.entry[t][mask];
    }
    assert(misses == 12 && value == 8 * (301717 - 78 * 3600));
    cout << "Forced " << misses << " excess " << value << endl;
    return 0;
#endif
#endif
    for (int t = 0; t < 192; ++t) {
        auto &e = edges[t];
        int i = __builtin_ctz(e.x ^ e.y);
        at[e.x][i] = at[e.y][i] = t;
    }
    // With all minima positive, some actual local cost is one.
    for (bool one : {true,false}) {
        each_one = one;
        int d = one ? 5 : 6;
        for (R = 0; R <= d; ++R) for (S = 0; S <= (one ? d-R : min(R,d-R)); ++S) {
            for (int k = 0; k < 6; ++k) {
                int v = k < S ? 0 : k < d-R ? 1 : k < d ? 2 : 3;
                label[1<<k] = v;
                label[63-(1<<k)] = (v+3)%6;
            }
            for (int k = 0; k < 15; ++k) {
                row[k] = 0;
                for (int u = pairs[k]; u; u &= u-1) row[k] += 1 << (3*label[u&-u]);
            }
            build_permutations();
            int start = one ? 1 : 0;
            for (auto k : row) start += price(k);
            if (start <= limit) search(0, start);
#ifdef PROVE_79
            cerr << "done " << one << " " << R << " " << S << " " << complete[limit] << " all "
                 << depth_count[0] << endl;
#endif
        }
    }
    cout << "Prefixes";
    for (auto n : branches) cout << ' ' << n;
    cout << "\nCost  Odd  Complete  Empty  Swaps  Alternate\n";
    for (int c = 10; c <= limit; ++c)
        cout << c << ' ' << odd_count[c] << ' ' << complete[c] << ' '
             << empty_count[c] << ' ' << swaps[c] << ' ' << alternate[c] << '\n';
#ifdef PROVE_79
    cout << "Balance cuts";
    for (int c = 10; c <= limit; ++c) cout << " " << balance_cut[c];
    cout << endl;
    cout << "Retries";
    for (int c = 10; c <= limit; ++c) cout << " " << retries[c];
    cout << " attempts " << attempts << endl;
#endif
    cout << "Two blanks " << second_empty << endl;
    cout << "By depth";
    for (int i = 0; i <= limit-10; ++i) cout << ' ' << depth_count[i];
    cout << endl;
#ifdef PROVE_79
    cout << "Priced " << priced << endl;
    cout << "Unresolved " << unresolved << endl;
    assert(!unresolved);
#ifdef PROVE_82
    cout << "Restarts " << restarts << " five axes " << five_axes
         << " longer visits " << long_calls << " final price tests " << price_tests
         << " final price cuts " << final_cuts << endl;
    assert(depth_count[0] == 410920755 && !second_empty);
    assert(restarts == 17914 && five_axes == 86);
    assert(price_tests == 1205 && price_tests == final_cuts);
#endif
#endif
}
#endif // CUBE_LIBRARY_90
