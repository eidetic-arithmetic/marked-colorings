// See Eight-Remainder.md. Local marginal tables on eight points.
#include <cassert>
#include <algorithm>
#include <iostream>
#include <array>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
const int X = 255;
int leftd[8], a[8][8], z[256], d;
int pc(int t) {
    return __builtin_popcount(t);
}
int block(int t) {
    return min(t, X - t);
}
using Tab = array<int, 128>;
vector<int> E;
long long countG, passG, passP;
int types[8][12]{};
struct Row {
    int e;
    vector<Tab> choices;
};

// Finish a missing C when only one term is unknown in the row equation.
bool complete(Tab c) {
    bool more = true;
    while (more) {
        more = false;
        for (int e : E)
            for (int p = 1; p < 256; p *= 2)
                if (!(p & e)) {
                    int k = 0, rem = 3 + 6 * z[e], last = 0;
                    for (int f : E)
                        if ((p & f) && !(f & e)) {
                            int i = block(e + f);
                            rem -= z[e] + z[f];
                            if (c[i] == -99) {
                                ++k;
                                last = i;
                            } else
                                rem -= c[i];
                        }
                    if (k == 0 && rem) return false;
                    if (k == 1) {
                        if (rem < -8 || rem > 27) return false;
                        c[last] = rem;
                        more = true;
                    }
                }
    }
    for (int i = 0; i < 128; ++i)
        if (pc(i) == 4) assert(c[i] != -99);
    // Recover the excess at each matching by (5).
    int sum[256]{}, hist[64]{}, counts[28]{};
    int ma = 0;
    for (int e : E)
        for (int f : E)
            if (e < f && !(e & f))
                for (int g : E)
                    if (f < g && !(g & (e + f))) {
                        int h = 255 - e - f - g;
                        if (g >= h) continue;
                        int v = z[e] + z[f] + z[g] + z[h] + c[block(e + f)] + c[block(e + g)] +
                                c[block(e + h)] - 1;
                        if (v < 0 || v % 4 || v > 4 * 27) return false;
                        for (int j : {e, f, g, h}) sum[j] += v / 4;
                        ++hist[v / 4];
                        ma = max(ma, v / 4);
                    }
    for (int e : E) {
        if (sum[e] != 3 + 6 * z[e]) return false;
        ++counts[z[e]];
    }
    assert(d == 4);
    assert(!counts[3] && !counts[4]);
    for (int t = 0; t < 128; ++t)
        if (pc(t) == 4 && c[t] > 3) return true;
    assert(ma <= 2);
    int a = counts[2], b = hist[2];
    assert((a == 0 && b == 6) || (a == 1 && b == 4) || (a == 3 && b == 0));
    ++types[a][b];
    return true;
}

// Merge the requirements from all edges of weight zero.
void join(const vector<Row> &all, int k, const Tab &c) {
    if (k == int(all.size())) {
        if (complete(c)) ++passP;
        return;
    }
    const Row &r = all[k];
    for (const Tab &v : r.choices) {
        Tab n = c;
        bool ok = true;
        for (int t = 0; t < 128; ++t)
            if (v[t] != -99) {
                if (n[t] != -99 && n[t] != v[t]) {
                    ok = false;
                    break;
                }
                n[t] = v[t];
            }
        if (ok) join(all, k + 1, n);
    }
}
void test() {
    ++countG;
    int low[128];
    fill_n(low, 128, -99);
    for (int e : E)
        for (int f : E)
            if (!(e & f)) {
                int u = block(e + f);
                low[u] = max(low[u], -z[e] - z[f]);
            }
    vector<Row> all;
    for (int e : E)
        if (z[e] == 0) {
            Row row{e, {}};
            for (int t : E)
                if (!(t & e)) {
                    Tab v;
                    v.fill(-99);
                    bool ok = true;
                    for (int f : E)
                        if (!(f & e)) {
                            int b = block(e + f);
                            v[b] = (t == f ? 3 : ((t & f) ? 0 : 1)) - z[f];
                            if (v[b] < low[b]) {
                                ok = false;
                                break;
                            }
                        }
                    if (ok) row.choices.push_back(v);
                }
            if (row.choices.empty()) return;
            all.push_back(move(row));
        }
    ++passG;
    sort(all.begin(), all.end(),
         [](const Row &r, const Row &s) { return r.choices.size() < s.choices.size(); });
    Tab c;
    c.fill(-99);
    join(all, 0, c);
}
// Sort each row on columns indistinguishable to all earlier rows.
void fillgraph(int i, int j) {
    if (i == 7) {
        if (!leftd[7]) test();
        return;
    }
    if (j == 8) {
        if (!leftd[i]) fillgraph(i + 1, i + 2);
        return;
    }
    int l = min(leftd[i], leftd[j]);
    if (j > i + 1) {
        bool same = true;
        for (int k = 0; k < i; k++)
            if (a[k][j] != a[k][j - 1]) same = false;
        if (same) l = min(l, a[i][j - 1]);
    }
    for (int u = 0; u <= l; ++u) {
        leftd[i] -= u;
        leftd[j] -= u;
        a[i][j] = z[(1 << i) + (1 << j)] = u;
        fillgraph(i, j + 1);
        leftd[i] += u;
        leftd[j] += u;
    }
}
int main() {
    for (int i = 0; i < 256; ++i)
        if (pc(i) == 2) E.push_back(i);
    for (int degree : {0, 4}) {
        d = degree;
        fill_n(leftd, 8, d);
        countG = passG = passP = 0;
        fillgraph(0, 1);
        cout << d << " degree " << countG << " " << passG << " " << passP << endl;
        if (!d) assert(!passP);
    }
    for (int a : {0, 1, 3})
        for (int b : {0, 4, 6})
            if (types[a][b])
                cout << "type " << a << " " << b << " copies " << types[a][b] << endl;
}
