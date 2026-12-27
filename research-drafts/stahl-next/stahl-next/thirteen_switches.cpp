// Minimum of the largest omission at 13 retained sites. See Thirteen-Switches.md.
// All projection and incoming tests use integer counts.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <vector>
#include <unordered_set>
#include <cstdint>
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
int limit;
inline int price(const Vec &a) {
    int W = 0, S = 0;
    for (int i = 0; i < 15; ++i) W += abs(a[i]);
    if (3 * W > limit - 15) return 999;
    for (auto k : J) {
        int u = a[k[0]], v = a[k[1]], w = a[k[2]];
        S += max(abs(v + w) - u, abs(v - w) + u);
    }
    return 3 * W + S;
}
using Code = uint32_t;
int k, b, classLimit;
int mainrow[16], ex[6], dir[100], signbit[100];
vector<array<Code, 16>> maps;
unordered_set<Code> done;
long long mains, all, cheap, passed, leftover;
int best[3125];
void prepare() {
    array<int, 5> a = {0, 1, 2, 3, 4};
    do
        for (int z = 0; z < 16; ++z) {
            array<Code, 16> perm{};
            for (int x = 0; x < 16; x++) {
                int y = z;
                for (int i = 0; i < 5; i++)
                    if (x >> i & 1) y ^= 1 << a[i];
                if (y >> 4) y ^= 31;
                perm[x] = Code(1) << (2 * y);
            }
            maps.push_back(perm);
        }
    while (next_permutation(a.begin(), a.end()));
    int n = 0;
    for (int i = 0; i < 5; i++)
        for (int x = 0; x < 32; x++)
            if (!(x >> i & 1)) {
                dir[n] = i;
                signbit[n++] = x;
            }
    assert(n == 80 && maps.size() == 1920);
    for (int i = 0; i < 5; i++) assert(p[i + 10] == (32 | (1 << i)));
}
// Minimize the number of forced central switches. The last main
// orientation may be fixed because reversing all signs preserves each minority.
int force(int key) {
    int &val = best[key];
    if (val >= 0) return val;
    val = 5;
    int cap[5];
    for (int i = 0; i < 5; i++) cap[i] = key % 5, key /= 5;
    for (int flips = 0; flips < (1 << (k - 1)); flips++) {
        int forced = 0;
        for (int i = 0; i < 5; i++) {
            int m = 0;
            for (int j = 0; j < k; j++) m += ((mainrow[j] >> i) ^ (flips >> j)) & 1;
            forced += min(m, k - m) > cap[i];
        }
        val = min(val, forced);
    }
    return val;
}
void check(const Vec &a, int P) {
    ++cheap;
    int W = 0;
    for (int i = 0; i < 15; i++) W += abs(a[i]);
    int T = (limit - P) / 6;
    if ((130 + W + 2 * T) % 4) T--;
    if (T < 0) return;
    // At a tie both largest-class switches must be tight if the excess is zero.
    int oc[5]{};
    for (int j = 0; j < b; j++) ++oc[dir[ex[j]]];
    int key = 0, center = 0;
    for (int i = 4; i >= 0; i--) {
        int v = abs(a[10 + i]);
        key = 5 * key + (v ? oc[i] : oc[i] / 2);
        center += (b - oc[i] + v) / 2;
    }
    int d = force(key);
    if (d > T) return;
    ++passed;
    // If all unchanged omissions other than the main one fall short
    // even with all incoming sites, the main losses must be replaced.
    int req[10]{};
    for (int j = 0; j < 10; j++) {
        int u = __builtin_ctz(p[j]), v = __builtin_ctz(p[j] & (p[j] - 1));
        int r = (13 - oc[u] - oc[v] + abs(a[j])) / 2;
        for (int s = 0; s < 2; s++)
            if ((s ? -1 : 1) * a[j] >= 0) {
                int om[5]{}, n = 0;
                for (int l = 0; l < b; l++) {
                    int z = dir[ex[l]];
                    if ((p[j] >> z) & 1) continue;
                    if (__builtin_parity(signbit[ex[l]] & p[j]) == s)
                        n++;
                    else
                        ++om[z];
                }
                if (*max_element(om, om + 5) + r < k) req[j] = max(req[j], r - n);
            }
    }
    // Discard at most T-d requirements, then compare their total
    // with the designated incoming capacity on the central pairs.
    sort(req, req + 10);
    int total = 0;
    for (int j = 0; j < 10 - T + d; j++) total += req[j];
    if (total > center + d) return;
    ++leftover;
}
void other(int count, int start, Vec a) {
    if (count == b) {
        ++all;
        int v = price(a);
        if (v <= limit) check(a, v);
        return;
    }
    for (int j = start; j < 80; j++) {
        ex[count] = j;
        other(count + 1, j, a + unit[dir[j]][signbit[j]]);
    }
}
// Two bits suffice per multiplicity. On meeting a new orbit, mark
// all its members and test every extra multiset at this representative.
void choose(int at, int start, Code code, Vec a) {
    if (at == k) {
        if (done.count(code)) return;
        for (auto &m : maps) {
            Code c = 0;
            for (int j = 0; j < k; j++) c += m[mainrow[j]];
            done.insert(c);
        }
        ++mains;
        memset(best, -1, sizeof best);
        other(0, 0, a);
        return;
    }
    for (int j = start; j < 16; j++)
        if (at < classLimit || mainrow[at - classLimit] != j) {
            mainrow[at] = j;
            choose(at + 1, j, code + (Code(1) << (2 * j)), a + unit[5][j]);
        }
}
int main() {
    init();
    prepare();
    cout << "k  main orbits  main lists  combined  price  central  final" << endl;
    for (k = 9; k <= 13; ++k) {
        b = 13 - k;
        limit = k == 9 ? 81 : 105;
        classLimit = (13 + limit / 3) / 16;
        assert(classLimit <= 3 && 2 * b < k);
        mains = all = cheap = passed = leftover = 0;
        done.clear();
        choose(0, 0, 0, {});
        cout << k << " " << mains << " " << done.size() << " " << all << " " << cheap << " "
             << passed << " " << leftover << endl;
        assert(!leftover);
    }
}
