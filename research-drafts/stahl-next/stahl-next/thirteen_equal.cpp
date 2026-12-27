// Thirteen losses on a six-cube. See Thirteen-Deficits.md and Thirteen-Structure.md.
// Default: equality at price at most 81. Use -DLIST_EQUAL or -DLIST_SLACK
// to emit oriented reductions without a price limit. Add -DLIST_LARGE
// for reductions with an omission count above nine.
// Use the common integer Fourier, symmetry, indexing and grouping routines.
#include "loss_orbits.hpp"
#ifdef NDEBUG
#error Assertions are required
#endif
constexpr int R = 13;
#include "loss_search.hpp"
#if defined(LIST_EQUAL) && defined(LIST_SLACK)
#error Select a single budget
#endif
#ifdef LIST_SLACK
#include "ten_spread.hpp"
#endif

#ifdef LIST_LARGE
#if !defined(LIST_SLACK) && !defined(LIST_EQUAL)
#error Select a listing mode
#endif
constexpr int omissionLimit = 13;
#else
constexpr int omissionLimit = 9;
#endif
int rawnorm[maximum + 1];

// Use all residual sign orbits. For each h maximize the individual
// excess q_h.f-1024 c over the odd half with the even half fixed,
// then enumerate all flips of nonnegative remaining excess.
namespace Residual {
alignas(64) short off[65536][16];
long long positive, leaves, roots;
int zbest;
void test(Word f, int m, int idx) {
    ++leaves;
    int c = cost(f);
    if (c >= 2 && c <= room) zbest = max(zbest, (m + c - 1) / c);
    for (int k = idx; k < 16; ++k)
        if (fee[k] <= m) test(f ^ (Word(1) << (16 + k)), m - fee[k], k + 1);
}
int firsttest(Word h) {
    ++roots;
    qh = image(h);
    zbest = 0;
    int q[16];
    int add[2][256]{};
    for (int i = 0; i < 16; ++i) q[i] = qh[vertex[1][i]];
    for (int i = 0; i < 2; ++i)
        for (int m = 0; m < 256; ++m)
            for (int k = 0; k < 8; ++k) add[i][m] += sign(m, k) * qh[vertex[0][i * 8 + k]];
    for (int i = 0; i < 65536; ++i) {
        int m = -16384 + add[0][i & 255] + add[1][i >> 8];
        for (int k = 0; k < 16; ++k) m += abs(q[k] + off[i][k]);
        if (m < 0) continue;
        ++positive;
        Word f = i;
        for (int k = 0; k < 16; ++k) {
            int a = off[i][k] + q[k];
            if (a < 0) f |= Word(1) << (16 + k);
            fee[k] = 2 * abs(a);
        }
        test(f, m, 0);
    }
    int gap = (1024 + zbest) * room;
    for (int x = 0; x < 32; ++x) gap -= qh[x] * at(h, x);
    return gap;
}

map<Word, int> select() {
    for (int i = 0; i < words; ++i)
        for (int k = 0; k < 16; ++k)
            for (int u = 0; u < 6; ++u)
                off[i][k] += 64 * linear[0][i][u] * sign(vertex[1][k], u);
    map<Word, int> selected;
    auto reps = representatives();
    assert(reps.size() == 37);
    for (int i : reps)
        for (int j = 0; j < words; ++j) {
            Word w = i + (Word(j) << 16);
            int c = cost(w);
            assert(c == 0 || c >= 2);
            if (c >= 2 && c <= maximum) rawnorm[c] = max(rawnorm[c], norm(image(w)));
            room = budget + c - 40;
            if (room < 2 || Orbit::key(w) != w) continue;
            if (firsttest(w) >= 0) selected[w] = zbest;
        }
    for (int i = 1; i <= maximum; i++) {
        maxnorm[i] = max(rawnorm[i], maxnorm[i - 1]);
        for (int j = 1; j < i; j++) maxnorm[i] = max(maxnorm[i], maxnorm[j] + maxnorm[i - j]);
    }
    cout << roots << " residual sign orbits, " << positive << " even halves, " << leaves
         << " individual checks, " << selected.size() << " retained orbits" << endl;
    return selected;
}
} // namespace Residual

// On x_i positive, keep the smaller disagreement set connected.
// Every component gives a separate flip of the signed coordinate.
Word coordinate[6];
int adjacent[6][words];
void initFission() {
    for (int i = 0; i < 6; i++) {
        for (int p : {0, 1})
            for (int k = 0; k < 16; k++)
                coordinate[i] |= Word((vertex[p][k] >> i) & 1) << (16 * p + k);
        for (int k = 0; k < 16; k++)
            for (int j = 0; j < 6; j++)
                if (i != j) {
                    int y = vertex[0][k] ^ (1 << j);
                    if (y >= 32) y ^= 63;
                    assert((vertex[1][k] ^ (1 << j)) == (y ^ 1) ||
                           (vertex[1][k] ^ (1 << j)) == (62 ^ y));
                    adjacent[i][1 << k] |= 1 << (y / 2);
                }
        for (int w = 1; w < words; w++)
            adjacent[i][w] = adjacent[i][w & (w - 1)] | adjacent[i][w & -w];
    }
}
bool disconnected(Word s, int i) {
    int a = half(s, 0), b = half(s, 1);
    if (!a) return (b & (b - 1)) != 0;
    if (!b) return (a & (a - 1)) != 0;
    if (a & ~adjacent[i][b] || b & ~adjacent[i][a]) return true;
    int e = a & -a;
    while (e != a) {
        int n = a & adjacent[i][b & adjacent[i][e]];
        if (e == n) return true;
        e = n;
    }
    return false;
}
bool indivisible(Word f) {
    for (int i = 0; i < 6; i++) {
        Word s = f ^ coordinate[i];
        int n = __builtin_popcount(s);
        if (n <= 16 && disconnected(s, i)) return false;
        if (n >= 16 && disconnected(~s, i)) return false;
    }
    return true;
}

// Every term except the last pays at most half the total gap.
void extendHalf(Word f, int scaled, int start) {
    int c = cost(f);
    if (c && c <= room - 2) {
        assert(scaled >= 0 && scaled % 16 == 0);
        ++generated;
        if (norm(minusQ(qH, image(f))) <= maxnorm[room - c] && indivisible(f))
            atoms.push_back({c, scaled / 16, f, indexOf(f)});
    }
    for (int i = start; i < 16; ++i)
        if (scaled + fee[i] <= 8 * gapLimit)
            extendHalf(f ^ (Word(1) << (16 + i)), scaled + fee[i], i + 1);
}
void prefixColumns() {
    atoms.clear();
    for (int i = 0; i < words; ++i) {
        const auto &a = linear[0][i];
        Word f = i;
        int low = 256 * A;
        for (int k = 0; k < 16; ++k) {
            low -= 16 * sign(i, k) * qh[vertex[0][k]];
            int y = vertex[1][k], d = 16 * qh[y];
            for (int j = 0; j < 6; ++j) d += A * sign(y, j) * a[j];
            low -= abs(d);
            fee[k] = 2 * abs(d);
            if (d < 0) f |= Word(1) << (16 + k);
        }
        if (low <= 8 * gapLimit) extendHalf(f, low, 0);
    }
    retained += atoms.size();
    sort(atoms.begin(), atoms.end(), [](const Atom &a, const Atom &b) {
        if (a.gap != b.gap) return a.gap < b.gap;
        if (a.c != b.c) return a.c > b.c;
        return a.id < b.id;
    });
}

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
bool eligible(const Signature &a) {
    int cost = 0;
    for (int i = 0; i < 15; ++i) cost += 3 * abs(a[i]);
    if (cost > 66) return false;
    for (auto &row : blocksOfThree) {
        int u = a[row[0]], v = a[row[1]], w = a[row[2]];
        cost += max(abs(v + w) - u, abs(v - w) + u);
    }
    return cost <= 81;
}
long long cutoff;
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
        if (++leaves > cutoff) return true;
        return eligible(a);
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
    cutoff = leaves + 500000;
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
    if (fillSites(0, 13, {})) return true;
    ++closed;
    return false;
}
} // namespace Support

// At saturation the payment in a direction must equal its smallest
// upper cap across the sixteen opposite pairs.
int mag[6][16];

#if defined(LIST_EQUAL) || defined(LIST_SLACK)
#include "thirteen_lists.hpp"
#else
long long survivors;
#endif
#ifndef LIST_SLACK
void losses(int d, const Edges &D) {
    ++expanded;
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
#ifdef LIST_EQUAL
            sites13[i][2 * j] = v / 2;
            sites13[i][2 * j + 1] = 0;
#endif
            counts[i] += v / 2;
            for (int t = 0; t < v / 2; ++t) a = addSite(a, i, vertex[0][j]);
        }
    }
    if (paymentSum != d + 3) return;
    int total = 0;
    for (int b : counts) total += b;
    assert(total == 13);
    assert(*max_element(counts.begin(), counts.end()) <= omissionLimit);
#ifdef LIST_EQUAL
    inspect(a, counts);
#else
    if (eligible(a)) {
        ++survivors;
        cerr << "eligible list at sign " << h << ", cost " << room << "\n";
    }
#endif
}

// In a group of signs with the same nonlinear part,
// directions can change only by complementing an entire mask.
namespace Restore {
constexpr Code ones = 0x1111111111111111ULL;
struct Variants {
    Edges base;
    int variable;
    vector<int> options;
};
vector<Variants> tab;
void group(int k, Variants &z) {
    z.options.clear();
    z.variable = 0;
    auto g = groups[k];
    for (int a = g.first; a < g.end; a++) {
        Word f = atoms[a].f;
        int s = 0;
        for (int i = 0; i < 6; i++) {
            Code v = endpoint[0][half(f, 0)][i] ^ endpoint[1][half(f, 1)][i];
            if (a == g.first)
                z.base[i] = v;
            else if (z.base[i] != v) {
                assert((z.base[i] ^ v) == ones);
                s |= 1 << i;
            }
        }
        z.variable |= s;
        z.options.push_back(s);
    }
}
Code zeroMask[6];
int shift[6];
int nz[6][16], sizes[6];
void initTarget() {
    tab.resize(groups.size() + 1);
    // Precompute on demand, since most groups never occur in an exact sum.
    for (auto &z : tab) z.options.clear();
    for (int i = 0; i < 6; i++) {
        shift[i] = -1;
        zeroMask[i] = 0;
        sizes[i] = 0;
        for (int j = 0; j < 16; j++) {
            if (mag[i][j])
                nz[i][sizes[i]++] = j;
            else {
                shift[i] = 4 * j;
                zeroMask[i] |= Code(15) << (4 * j);
            }
        }
    }
}
bool possible(int i, Code v) {
    int u = 100;
    if (shift[i] >= 0) {
        u = (v >> shift[i]) & 15;
        if ((v ^ ones * u) & zeroMask[i]) return false;
    } else
        for (int j = 0; j < 16; j++) u = min(u, int(v >> (4 * j) & 15) + mag[i][j]);
    int count = 0;
    for (int k = 0; k < sizes[i]; k++) {
        int j = nz[i][k], t = mag[i][j], r = int(v >> (4 * j) & 15) + t - u;
        if (r < 0 || r > 2 * t || r % 2) return false;
        count += r;
    }
    return count <= 2 * omissionLimit;
}
bool live[6][1 << depth];
int nvar[6];
Code masks[6][depth];
bool build(int i, int t, int b, Code z) {
    if (t == nvar[i]) return live[i][b] = possible(i, z);
    Code x = masks[i][t];
    bool a = build(i, t + 1, 2 * b, z + x), c = build(i, t + 1, 2 * b + 1, z + (x ^ ones));
    return live[i][b] = a || c;
}
void restore(int t, int d, int start, const Vec &prefix, const Edges &D) {
    if (t == d) {
        losses(d, D);
        return;
    }
    auto &z = tab[chosen[t]];
    for (int j = start; j < int(z.options.size()); j++) {
        int opt = z.options[j];
        Vec next = prefix;
        bool ok = true;
        for (int m = z.variable; m; m &= m - 1) {
            int i = __builtin_ctz(m);
            next[i] = 2 * prefix[i] + ((opt >> i) & 1);
            if (!live[i][next[i]]) {
                ok = false;
                break;
            }
        }
        if (!ok) continue;
        Edges v = D;
        for (int i = 0; i < 6; i++) v[i] += z.base[i] ^ ((opt >> i & 1) ? ones : 0);
        restore(t + 1, d, t + 1 < d && chosen[t + 1] == chosen[t] ? j : 0, next, v);
    }
}
long long cut;
void beginSum(int d) {
    Vec order{0, 1, 2, 3, 4, 5};
    Edges fixed{};
    fill(begin(nvar), end(nvar), 0);
    for (int t = 0; t < d; t++) {
        int k = chosen[t];
        auto &z = tab[k];
        if (z.options.empty() || groups[k].block < 0) group(k, z);
        for (int i = 0; i < 6; i++) {
            if (z.variable >> i & 1)
                masks[i][nvar[i]++] = z.base[i];
            else
                fixed[i] += z.base[i];
        }
    }
    for (int i = 1; i < 6; i++)
        for (int j = i; j > 0 && nvar[order[j]] < nvar[order[j - 1]]; j--)
            swap(order[j], order[j - 1]);
    for (int i : order)
        if (!build(i, 0, 1, fixed[i])) {
            ++cut;
            return;
        }
    restore(0, d, 0, Vec{1, 1, 1, 1, 1, 1}, Edges{});
}
} // namespace Restore
void complete(int d) {
    ++exact;
    Restore::beginSum(d);
}
#endif
// Project off all six coordinate functions separately on the even half.
// Once the even values are prescribed the affine correction is fixed.
constexpr int bitsHalf = 18;
int headHalf[2][1 << bitsHalf], linkHalf[2][words];
Code idHalf[2][words], wtEven[32];
int binHalf(Code u) { return ((u ^ (u >> 31)) * 0x9e3779b97f4a7c15ULL) >> (64 - bitsHalf); }
void tableHalf() {
    Code moment[6]{};
    for (int x : vertex[0])
        for (int i = 0; i < 6; i++) moment[i] += weight[x] * sign(x, i);
    for (int x : vertex[0]) {
        wtEven[x] = 16 * weight[x];
        for (int i = 0; i < 6; i++) wtEven[x] -= sign(x, i) * moment[i];
    }
    for (int p : {0, 1}) {
        fill(begin(headHalf[p]), end(headHalf[p]), -1);
        for (int i = 0; i < words; i++) {
            Code v = 0;
            if (!p)
                for (int k = 0; k < 16; k++) v += wtEven[vertex[0][k]] * sign(i, k);
            else
                v = part[2][i & 255] + part[3][i >> 8];
            idHalf[p][i] = v;
            int &b = headHalf[p][binHalf(v)];
            linkHalf[p][i] = b;
            b = i;
        }
    }
}

void lastSign(int d, int left, int slack, Code rem, Code ev, const Qvec &q) {
    int st = atoms.size();
    for (int a = headHalf[0][binHalf(ev)]; a >= 0; a = linkHalf[0][a]) {
        if (idHalf[0][a] != ev) continue;
        Code z = rem - part[0][a & 255] - part[1][a >> 8];
        for (int b = headHalf[1][binHalf(z)]; b >= 0; b = linkHalf[1][b]) {
            if (idHalf[1][b] != z) continue;
            Word f = a + (Word(b) << 16);
            if (cost(f) != left || image(f) != q || !indivisible(f)) continue;
            int g = A * left;
            for (int x = 0; x < 32; x++) g -= qh[x] * at(f, x);
            assert(slack == g);
            atoms.push_back({left, g, f, rem});
        }
    }
    if (st < int(atoms.size())) {
        chosen[d] = groups.size();
        groups.push_back({st, int(atoms.size()), -1});
        complete(d + 1);
        groups.pop_back();
        atoms.resize(st);
    }
}
// Bound the norm of the remaining sum for at most k more terms.
// Allow a final column outside the prefix list.
int termNorm[depth + 1][maximum + 1];
void initBound() {
    for (int j = 0; j <= depth; j++)
        for (int c = 0; c <= maximum; c++) termNorm[j][c] = c ? -1000000 : 0;
    for (int j = 1; j <= depth; j++)
        for (int c = 2; c <= maximum; c++)
            for (int a = 2; a <= c; a++)
                termNorm[j][c] = max(termNorm[j][c], rawnorm[a] + termNorm[j - 1][c - a]);
}
struct Info {
    int largest = 0;
    int low[maximum + 1];
    int high[maximum + 1];
};
vector<Info> info;
map<pair<int, int>, int> location;
void bounds() {
    info.clear();
    info.resize(blocks.size() + 1);
    location.clear();
    const int INF = 100000000;
    for (int c = 0; c <= room; c++) {
        info.back().low[c] = c >= 2 ? gapLimit / 2 + 1 : INF;
        info.back().high[c] = c >= 2 ? rawnorm[c] : -INF;
    }
    for (int i = int(blocks.size()) - 1; i >= 0; --i) {
        auto &p = blocks[i];
        location[{p.c, p.gap}] = i;
        auto &z = info[i];
        z = info[i + 1];
        z.largest = 0;
        for (int k = p.first; k < p.end; ++k) z.largest = max(z.largest, norm(payment(k)));
        for (int c = p.c; c <= room; c++) {
            z.low[c] = min(z.low[c], p.gap + (c == p.c ? 0 : z.low[c - p.c]));
            z.high[c] = max(z.high[c], z.largest + (c == p.c ? 0 : z.high[c - p.c]));
        }
    }
}
void walk(int d, int start, int left, int slack, Code rem, Code ev, const Qvec &q) {
    ++nodes;
    int first = start == int(groups.size()) ? int(blocks.size()) : groups[start].block;
    int n = norm(q);
    // The empty prefix also allows a single sign of full cost.
    if (n > info[first].high[left] || (d && slack < info[first].low[left])) return;
    if (n <= rawnorm[left]) {
        if (slack > gapLimit / 2 || !d)
            lastSign(d, left, slack, rem, ev, q);
        else
            for (int k = head[bucket(rem)]; k >= 0; k = sibling[k]) {
                auto &a = atoms[groups[k].first];
                if (k >= start && a.id == rem && a.c == left && a.gap == slack &&
                    payment(k) == q) {
                    chosen[d] = k;
                    complete(d + 1);
                }
            }
    }
    if (left < 4) return;
    for (int i = first; i < int(blocks.size()); ++i) {
        const auto &p = blocks[i];
        if (p.gap * 2 > slack) break;
        if (p.c > left - 2) continue;
        int r = left - p.c, g = slack - p.gap, hi = info[i].high[r];
        if (info[i].low[r] > g || n > info[i].largest + hi) continue;
        int count = r / 2;
        if (p.gap && p.gap * count > g) count = g / p.gap;
        hi = min(hi, termNorm[count][r]);
        if (n > info[i].largest + hi) continue;
        // Only one more sign can follow this block. If the partner
        // belongs to the prefix table, iterate the shorter range.
        if (count == 1 && g <= gapLimit / 2) {
            auto it = location.find({r, g});
            if (it == location.end() || it->second < i) continue;
            int j = it->second;
            auto &z = blocks[j];
            hi = info[j].largest;
            if (n > info[i].largest + hi) continue;
            bool rev = z.end - z.first < p.end - max(start, p.first);
            auto &u = rev ? z : p;
            auto &v = rev ? p : z;
            int lastStart = max(start, v.first);

            for (int k = max(start, u.first); k < u.end; k++) {
                Code a = rem - atoms[groups[k].first].id;
                for (int t = head[bucket(a)]; t >= 0; t = sibling[t]) {
                    if (t < lastStart || t >= v.end || (i == j && t < k) ||
                        atoms[groups[t].first].id != a)
                        continue;
                    if (minusQ(q, payment(k)) != payment(t)) continue;
                    chosen[d] = rev ? t : k;
                    chosen[d + 1] = rev ? k : t;
                    complete(d + 2);
                }
            }
            continue;
        }

        for (int k = max(start, p.first); k < p.end; ++k) {
            auto v = minusQ(q, payment(k));
            if (norm(v) > hi || !keep(d, k, p)) continue;
            chosen[d] = k;
            auto a = atoms[groups[k].first];
            walk(d + 1, k, r, g, rem - a.id, ev - idHalf[0][half(a.f, 0)], v);
        }
    }
}
// The same signed permutation acts on a magnitude increment without the sign.
// Search one vector for each orbit under the stabilizer of h.
vector<int> stabilizerH, stabilizerSign;
void getStabilizer() {
    stabilizerSign.clear();
    for (int i = 0; i < 2 * int(Orbit::maps.size()); ++i)
        if (Orbit::transform(h, i) == h) stabilizerSign.push_back(i);
}
bool canonicalH(int t) {
    if (!t) {
        stabilizerH = stabilizerSign;
        return true;
    }
    stabilizerH.clear();
    for (int i : stabilizerSign) {
        auto &m = Orbit::maps[i / 2];
        int cmp = 0;
        for (int x = 0; x < 32 && !cmp; ++x) {
            int e = __builtin_parity(x);
            int z = vertex[e ^ (i & 1)][m.src[e][x / 2]];
            cmp = abs(H[x]) - abs(H[z]);
        }
        if (cmp < 0) return false;
        if (!cmp) stabilizerH.push_back(i);
    }
    return true;
}

long long searches;
void compute(Code rem) {
    ++searches;
    sym[0] = stabilizerH;
    Code ev = 0;
    for (int x : vertex[0]) ev += wtEven[x] * H[x];
    prefixColumns();
    prepare();
    bounds();
#ifdef LIST_SLACK
    // A single prefix table built at the largest possible cost covers
    // every lower cost. Each unit decrease saves exactly A in total gap.
    for (int c = room; c >= 2 && gapLimit - (room - c) * A >= 0; --c)
        walk(0, 0, c, gapLimit - (room - c) * A, rem, ev, qH);
#else
    Restore::initTarget();
    walk(0, 0, room, gapLimit, rem, ev, qH);
#endif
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
    // At equality a single active direction would bear all thirteen losses.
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
#ifdef LIST_SLACK
    // At least four losses outside a unique active direction use two units.
    room -= 1 + (omissionLimit == 9 && active == 1);
#endif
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
#ifdef LIST_SLACK
        if (canonicalH(t)) {
#elif defined(LIST_EQUAL)
        if ((omissionLimit == 13 || active > 1) && canonicalH(t)) {
#else
        if (active > 1 && canonicalH(t) && (gapLimit < 5600 || Support::possible())) {
#endif
            for (int x = 0; x < 32; ++x) qH[x] = entry(x, H[x], a, b);
            compute(rem);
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
    auto signs = Residual::select();
    tableHalf();
    initFission();
    initBound();
    int done = 0;
    for (auto [w, z] : signs) {
        h = w;
        getStabilizer();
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
        if (++done % 2000 == 0 || done == int(signs.size()))
            cout << done << " orbits, " << nodes << " nodes, " << exact << " sums, " << expanded
                 << " allocations" << endl;
    }
    for (int i = 0; i <= 3; ++i) cout << i << " increments: " << number[i] << " targets\n";
    cout << Support::attempts << " support tests, " << Support::closed << " closed, "
         << Support::leaves << " lists\n";
    cout << searches << " targets searched, " << generated << " prefix columns, " << retained
         << " after filters\n";
#if defined(LIST_EQUAL) || defined(LIST_SLACK)
    cout << exact << " sums, " << affordable << " reductions, " << small << " listed"
         << endl;
#else
    cout << Restore::cut << " sums cut by direction, " << survivors << " eligible lists"
         << endl;
    assert(!survivors);
#endif
}
