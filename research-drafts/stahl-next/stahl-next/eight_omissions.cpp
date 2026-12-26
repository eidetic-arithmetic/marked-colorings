// See Eight-Omissions.md. Compile in C++17 with assertions enabled.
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
    if (W > 20) return 99;
    for (auto k : J) {
        int u = a[k[0]], v = a[k[1]], w = a[k[2]];
        S += max(abs(v + w) - u, abs(v - w) + u);
    }
    return 3 * W + S;
}
int k, ext[5], exdir[5], extsplit[5][2], gone[5][2], oc[16];
long long runs, good, ori, surv;
long long simultaneous, alternatives[6];

// For each partition count survival directly on both opposite switches.
// A new edge in a switched block is indexed by its bit on the lower coordinate.
bool triplets(int mask) {
    for (auto &kk : J) {
        int a[8]{}, bits[8]{};
        for (int z = 0; z < 12; z++) {
            int ell = z < k ? 5 : exdir[z - k],
                x = z < k ? (oc[z] ^ ((mask >> z & 1) ? 31 : 0)) : ext[z - k];
            for (int t = 0; t < 8; t++) {
                bool ok = true;
                int which = -1;
                for (int i = 0; i < 3; i++) {
                    int y = p[kk[i] - 16], f = t >> i & 1;
                    if (y & (1 << ell)) {
                        int first = y & -y;
                        which = 2 * i +
                                ((first == (1 << ell)) ? (bool(y & x) ^ f) : int(!(x & first)));
                    } else if (__builtin_parity(y & x) != f)
                        ok = false;
                }
                assert(0 <= which && which < 6);
                if (ok) {
                    a[t]++;
                    bits[t] |= 1 << which;
                }
            }
        }
        int best = 100;
        for (int t = 0; t < 4; t++) best = min(best, a[t] + a[7 - t]);
        for (int t = 0; t < 8; t++)
            if (a[t] + a[7 - t] == best && __builtin_popcount(bits[t]) >= 3) return true;
    }
    return false;
}
void present(int mask, int P) {
    int vals[5]{};
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < 5; ++j) vals[j] += (((oc[i] >> j) ^ (mask >> i)) & 1);
    int d = 0;
    for (int j = 0; j < 5; j++) {
        int n = vals[j], s = extsplit[j][0], t = extsplit[j][1];
        // forbidden when neither of the two new omissions can have size k
        // r parity removed means x_i xor x_j == r are dropped, so x_j=0 (i omitted)
        // lands on same new edge as x_i=r (j omitted).
        bool extra = false;
        for (int r = 0; r <= 1; r++)
            if (gone[j][r] >= gone[j][1 - r]) {
                int w = n + extsplit[j][1 - r];
                if (max(w, k + s + t - w) < k) extra = true;
            }
        d += extra;
    }
    ++ori;
    if (P + 6 * d > 60) return;
    ++surv;
    int typ = 0;
    for (int j = 0; j < 5; j++) typ += extsplit[j][0] + extsplit[j][1] > 0;
    if (k == 10) {
        assert(typ == 1 && P == 36 && d == 4);
        assert(triplets(mask));
        ++simultaneous;
    } else {
        assert(k == 8 && typ <= 2 && P == 36 && 2 <= d && d <= 4);
        ++alternatives[d];
    }
}
// Use distinct antipodal classes at omission 5. Bit 4 zero represents a class.
void choose(int j, int start, Vec a) {
    if (j == k) {
        ++runs;
        int P = price(a);
        if (P > 60) return;
        ++good;
        for (int mask = 0; mask < (1 << k); mask++) present(mask, P);
        return;
    }
    for (int i = start; i <= 16 - k + j; i++) {
        oc[j] = i;
        choose(j + 1, i + 1, a + unit[5][i]);
    }
}
void solve() {
    Vec a{};
    memset(extsplit, 0, sizeof extsplit);
    memset(gone, 0, sizeof gone);
    for (int i = 0; i < 12 - k; i++) {
        int j = exdir[i], x = ext[i];
        a = a + unit[j][x];
        ++extsplit[j][x >> 5];
        for (int l = 0; l < 5; l++)
            if (l != j) ++gone[l][(x >> 5) ^ (x >> l & 1)];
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
    assert(1 <= pos && pos <= 4);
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
    for (k = 11; k >= 8; --k) {
        runs = good = ori = surv = extras = simultaneous = 0;
        list1[0] = 0;
        other(0, 1);
        if (k == 11 || k == 9) assert(!good);
        if (k == 10) assert(surv == 3080 && simultaneous == surv);
        if (k == 8)
            assert(surv == 43184 &&
                   alternatives[2] + alternatives[3] + alternatives[4] == surv);
        cout << "k " << k << " extras " << extras << " runs " << runs << " good " << good
             << " orient " << ori << " surv " << surv << endl;
        if (k == 8)
            cout << "forced switches 2,3,4: " << alternatives[2] << " " << alternatives[3]
                 << " " << alternatives[4] << endl;
    }
}
