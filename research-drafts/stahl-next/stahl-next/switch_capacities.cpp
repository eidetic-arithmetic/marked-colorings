// See Fifty-Five.md. Compile in C++17 with assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
using Vec = array<signed char, 32>;
// p contains two-bit masks and each row of J indexes three complementary blocks.
int p[15], J[15][3];
Vec unit[6][64];
void init() {
    int s = 0;
    for (int x = 0; x < 64; ++x)
        if (__builtin_popcount(x) == 2) p[s++] = x;
    s = 0;
    for (int i = 0; i < 15; i++)
        for (int j = i + 1; j < 15; j++)
            for (int k = j + 1; k < 15; k++)
                if ((p[i] | p[j] | p[k]) == 63) {
                    J[s][0] = 16 + i;
                    J[s][1] = 16 + j;
                    J[s++][2] = 16 + k;
                }
    assert(s == 15);
    for (int i = 0; i < 6; i++)
        for (int x = 0; x < 64; x++)
            for (int j = 0; j < 15; j++) {
                if (p[j] & (1 << i))
                    unit[i][x][j + 16] = __builtin_parity(x & ~p[j]) ? -1 : 1;
                else
                    unit[i][x][j] = __builtin_parity(x & p[j]) ? -1 : 1;
            }
}
Vec operator+(Vec a, const Vec &b) {
    for (int i = 0; i < 32; i++) a[i] += b[i];
    return a;
}
// The first fifteen entries hold w, entries 16 through 30 hold q.
int price(const Vec &a) {
    int W = 0, S = 0;
    for (int i = 0; i < 15; ++i) W += abs(a[i]);
    if (W > 36) return 999;
    for (auto k : J) {
        int u = a[k[0]], v = a[k[1]], w = a[k[2]];
        S += max(abs(v + w) - u, abs(v - w) + u);
    }
    return 3 * W + S;
}
int k, ext[2], exdir[2], gone[5][2], oc[12];
long long runs, good, candidates, survivors;
int omitted[5], aext[10][2], edges[10][2];

void check(const Vec &a, int P) {
    int budget = (108 - P) / 6, b = 12 - k;
    int req[10]{}, big[5]{}, positive = 0, possible = 0;
    for (int j = 0; j < 5; ++j) big[j] = max(gone[j][0], gone[j][1]) + 1;
    // ban[m] excludes having all the coordinates of m unforced.
    bool ban[32]{};
    for (int i = 0; i < 10; ++i) {
        int r[2];
        r[0] = (k + a[i] - aext[i][0] + aext[i][1]) / 2;
        r[1] = k - r[0];
        int u = edges[i][0], v = edges[i][1];
        if (min(r[0], r[1]) > omitted[u] + omitted[v]) ban[p[i]] = true;
        for (int x = 0; x < 2; ++x)
            if (r[x] + aext[i][x] >= r[1-x] + aext[i][1-x] && r[1-x] > b)
                req[i] = max(req[i], r[x]);
        if (!req[i]) continue;
        ++positive;
        assert(req[i] >= 5);
        if (req[i] <= big[u] + big[v]) ++possible;
    }
    if (positive - budget > possible) return;
    ++candidates;
    for (int m = 1; m < 32; ++m)
        for (int t = m; t; t &= t-1)
            if (ban[m ^ (t & -t)]) ban[m] = true;

    for (int f = 0; f < 32; ++f) {
        int d = __builtin_popcount(f);
        if (d > budget || ban[31 ^ f]) continue;
        int need = positive - budget + d;
        if (need > possible) continue;
        int allowed = 0, total = 0, cap[5];
        for (int v = 0; v < 5; ++v) {
            cap[v] = big[v] - 1 + ((f >> v) & 1);
            total += cap[v];
        }
        for (int i = 0; i < 10; ++i)
            if (req[i] && req[i] <= cap[edges[i][0]] + cap[edges[i][1]]) ++allowed;
        if (need > allowed || 5 * need > total) continue;
        ++survivors;
        return;
    }
}
void choose(int j, int start, Vec a) {
    if (j == k) {
        ++runs;
        int P = price(a);
        if (P > 108) return;
        ++good;
        check(a, P);
        return;
    }
    for (int i = start; i < 16; i++) if (j < 3 || oc[j-3] != i) {
        oc[j] = i;
        choose(j + 1, i, a + unit[5][i]);
    }
}
void solve() {
    Vec a{};
    memset(omitted, 0, sizeof omitted);
    memset(gone, 0, sizeof gone);
    for (int i = 0; i < 12 - k; i++) {
        int j = exdir[i], x = ext[i];
        a = a + unit[j][x];
        ++omitted[j];
        for (int l = 0; l < 5; l++)
            if (l != j) ++gone[l][(x >> 5) ^ (x >> l & 1)];
    }
    for (int j = 0; j < 10; j++) {
        int x = p[j] & -p[j], y = p[j] ^ x;
        edges[j][0] = __builtin_ctz(x);
        edges[j][1] = __builtin_ctz(y);
        aext[j][0] = aext[j][1] = 0;
        for (int t = 0; t < 12 - k; t++)
            if (!(p[j] >> exdir[t] & 1)) ++aext[j][__builtin_parity(ext[t] & p[j])];
    }
    choose(0, 0, a);
}
vector<array<int, 160>> transformations;
int site[160], inv[6][64], direction[160];
void prepare() {
    // Fix the first extra occurrence to have omission 0 and all chosen bits zero.
    // The remaining group permutes 1,...,4 and allows the flip at 0.
    int next = 0;
    for (int i = 0; i < 5; i++)
        for (int x = 0; x < 64; x++)
            if (!(x >> i & 1)) {
                direction[next] = i;
                site[next] = x;
                inv[i][x] = next++;
            }
    assert(next == 160);
    int p[6] = {0, 1, 2, 3, 4, 5};
    do
        for (int s = 0; s < 2; s++) {
            array<int, 160> m{};
            for (int i = 0; i < 160; i++) {
                int y = s;
                for (int j = 0; j < 6; j++)
                    if (site[i] >> j & 1) y ^= 1 << p[j];
                m[i] = inv[p[direction[i]]][y & ~(1 << p[direction[i]])];
            }
            transformations.push_back(m);
        }
    while (next_permutation(p + 1, p + 5));
    assert(transformations.size() == 48);
}
int list1[6];
long long extras;
void other(int s, int pos) {
    assert(1 <= pos && pos <= 2);
    if (pos == 12 - k) {
        array<int, 6> y{};
        copy(list1, list1 + pos, y.begin());
        for (const auto &m : transformations) {
            array<int, 6> z{};
            for (int i = 0; i < pos; i++) z[i] = m[list1[i]];
            for (int i = 1; i < pos; i++)
                for (int j = i; j > 0 && z[j] < z[j - 1]; --j) swap(z[j], z[j - 1]);
            if (z < y) return;
        }
        for (int i = 0; i < pos; i++) {
            ext[i] = site[list1[i]];
            exdir[i] = direction[list1[i]];
        }
        ++extras;
        solve();
        return;
    }
    for (int i = s; i < 160; ++i) {
        list1[pos] = i;
        other(i, pos + 1);
    }
}

int main() {
    init();
    prepare();
    for (k = 12; k >= 10; --k) {
        runs = good = candidates = survivors = extras = 0;
        if (k == 12) {
            ++extras;  // the empty list
            solve();
        } else {
            list1[0] = 0;
            other(0, 1);
        }
        cout << k << " " << extras << " " << runs << " " << good << " "
             << candidates << " " << survivors << endl;
        assert(survivors == 0);
    }
}
