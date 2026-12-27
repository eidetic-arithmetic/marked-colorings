// All completions at thirteen, and the equality test in Sixty-Deficits.md.
// Inputs from the four list modes of thirteen_equal.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <set>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Assertions must be enabled
#endif
constexpr int n = 13;
using Row = array<int, n>;
vector<int> cube;
vector<array<int, 3>> triples;
int masks[15], sig[384][30];
int index2[6][6];
int parity(int y, int u, int v) { return ((y >> u) ^ (y >> v)) & 1; }
Row layer;
void init() {
    int z = 0;
    for (int i = 0; i < 6; i++)
        for (int j = i + 1; j < 6; j++) {
            index2[i][j] = index2[j][i] = z;
            masks[z++] = (1 << i) | (1 << j);
        }
    for (int a = 0; a < 15; ++a)
        for (int b = a + 1; b < 15; ++b)
            for (int c = b + 1; c < 15; ++c)
                if ((masks[a] | masks[b] | masks[c]) == 63) triples.push_back({a, b, c});
    assert(triples.size() == 15);
    int l = 0;
    for (int s = 0; s < 384; s++) {
        int i = s / 64, x = s % 64;
        if (x >> i & 1) continue;
        cube.push_back(s);
        if (i == 5 && __builtin_popcount(x) == 2) layer[l++] = s;
        for (int j = 0; j < 15; ++j) {
            bool q = masks[j] >> i & 1;
            int f = q ? 63 ^ masks[j] : masks[j];
            sig[s][j + 15 * q] = __builtin_parity(x & f) ? -1 : 1;
        }
    }
    assert(l == 10 && cube.size() == 192);
}
long long countCases[14];
int thresholds[14];
long long equality[14];
void check(const Row &t) {
    int om[6]{}, s[30]{};
    for (int y : t) {
        ++om[y / 64];
        for (int j = 0; j < 30; j++) s[j] += sig[y][j];
    }
    int i = max_element(om, om + 6) - om, k = om[i];
    assert(k >= 9 && 2 * (n - k) < k);
    countCases[k]++;
    int W = 0, S = 0;
    for (int j = 0; j < 15; j++) W += abs(s[j]);
    for (auto a : triples) {
        int x = s[a[0] + 15], y = s[a[1] + 15], z = s[a[2] + 15];
        S += max(abs(y + z) - x, abs(y - z) + x);
    }
    int P = 3 * W + S;
    // Use the actual orientations of the most frequent omission.
    int d = 0, cent = 0, largest = 0;
    for (int j = 0; j < 6; j++)
        if (i != j) {
            int ones = 0;
            for (int y : t)
                if (y / 64 == i) ones += y >> j & 1;
            int w = abs(s[index2[i][j]]);
            int r = (n - k - om[j] + w) / 2;
            cent += r;
            largest = max(largest, r);
            int m = min(ones, k - ones);
            d += (w ? m : 2 * m) > om[j];
        }
    // At an ordinary switch record the main occurrences to replace.
    int req[10]{}, nr = 0;
    for (int u = 0; u < 6; u++)
        if (u != i)
            for (int v = u + 1; v < 6; v++)
                if (v != i) {
                    int w = s[index2[u][v]], r = (n - om[u] - om[v] + abs(w)) / 2;
                    int best = 0;
                    for (int bit = 0; bit < 2; bit++)
                        if ((bit ? -w : w) >= 0) {
                            int mainRemoved = 0, other[6]{};
                            for (int y : t) {
                                int j = y / 64;
                                if (j == u || j == v) continue;
                                if (parity(y, u, v) == bit)
                                    mainRemoved += (j == i);
                                else if (j != i)
                                    other[j]++;
                            }
                            if (*max_element(other, other + 6) + r < k)
                                best = max(best, mainRemoved);
                        }
                    req[nr++] = best;
                }
    assert(nr == 10);
    sort(req, req + 10);
    // First possible total excess after the two-charge test.
    int T = d;
    for (;; T++) {
        if ((10 * n + W + 2 * T) % 4) continue;
        int need = 0;
        for (int j = 0; j < 10 - T + d; j++) need += req[j];
        if (need <= cent + d) break;
    }
    int H = P + 6 * T;
    thresholds[k] = min(thresholds[k], H);
    assert(H >= 153);
    if (H > 153) return;
    ++equality[k];
    assert(k >= 11 && P == 63 && T == 15 && d == 5 && largest <= 1 && req[0] >= 5);
    // In the putative equality case, compare with one excess on each pair.
    int odd[6]{};
    for (auto a : triples) {
        int x = s[a[0] + 15], y = s[a[1] + 15], z = s[a[2] + 15];
        int sigma = max(abs(y + z) - x, abs(y - z) + x);
        assert((n - sigma) % 2 == 0);
        int delta = 2 * n - (n - sigma) / 2;
        int j = -1;
        for (int l : a) {
            int u = __builtin_ctz(masks[l]), v = __builtin_ctz(masks[l] & (masks[l] - 1));
            delta -= 1 + (n - om[u] - om[v] + abs(s[l])) / 2;
            if (u == i || v == i) j = u ^ v ^ i;
        }
        assert(j >= 0 && j != i);
        odd[j] += (delta % 2 != 0);
    }
    sort(odd, odd + 6); // includes one unused zero at i
    for (int j = 0; j < 6; j++) assert(odd[j] == (j < 3 ? 0 : 2));
}
void read(const char *path, int rows) {
    ifstream f(path);
    assert(f);
    int lines = 0, shortList = 0, partial = 0;
    string line;
    while (getline(f, line)) {
        istringstream in(line);
        int k, p, w, s, y;
        in >> k >> p >> w >> s;
        assert(in);
        Row t{};
        int l = 0, om[6]{};
        while (in >> y) {
            assert(l < n && find(cube.begin(), cube.end(), y) != cube.end());
            t[l++] = y;
            om[y / 64]++;
        }
        int i = max_element(om, om + 6) - om;
        assert(om[i] == k && l >= 10);
        lines++;
        // Length twelve costs just one arbitrary extra. For shorter rows
        // verify a full layer, whose arbitrary three extras are checked once below.
        if (l == 13)
            check(t);
        else if (l == 12) {
            ++partial;
            for (int b : cube) t[12] = b, check(t);
        } else {
            ++shortList;
            bool has = false;
            for (int z = 0; z < 64; ++z)
                if (!(z >> i & 1)) {
                    set<int> a;
                    for (int j = 0; j < l; j++)
                        if (t[j] / 64 == i && __builtin_popcount((t[j] % 64) ^ z) == 2)
                            a.insert(t[j]);
                    if (a.size() == 10) has = true;
                }
            assert(has);
        }
    }
    cout << path << " " << lines << " " << shortList << " " << partial << endl;
    assert(lines == rows);
}
int main(int argc, char **argv) {
    assert(argc == 5);
    init();
    fill(thresholds, thresholds + 14, 1000);
    int rows[4] = {1384, 1459, 73529, 9030};
    for (int j = 0; j < 4; j++) read(argv[j + 1], rows[j]);
    for (int a : cube)
        for (int b : cube)
            if (b >= a)
                for (int c : cube)
                    if (c >= b) {
                        Row t = layer;
                        t[10] = a;
                        t[11] = b;
                        t[12] = c;
                        check(t);
                    }
    for (int k = 9; k <= 13; k++)
        cout << k << " " << countCases[k] << " " << thresholds[k] << " " << equality[k] << endl;
}
