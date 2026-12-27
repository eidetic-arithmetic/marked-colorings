// Two-edge tables. See Eight-Remainder.md and Simultaneous-Pairings.md.
// For small demands see Small-Covers.md. For 13 see Thirteen-Cover.md.
// Define COVER_1, COVER_2, COVER_4, COVER_8, COVER_9, COVER_13, COVER_19
// or COVER_21. For COVER_6 and COVER_14 see Low-Excess.md.
// The default checks eleven.
#include <algorithm>
#include <cassert>
#include <iostream>
#ifdef NDEBUG
#error Enable assertions for this check
#endif

constexpr int n = 12;
long long marginal;
#if defined(COVER_1)
constexpr int L = 6, floorT = 11, floorB = 11;
#elif defined(COVER_2)
constexpr int L = 10, floorT = 18, floorB = 19;
#elif defined(COVER_4)
constexpr int L = 18, floorT = 33, floorB = 35;
#elif defined(COVER_6)
constexpr int L = 27, floorT = 50, floorB = 54;
#elif defined(COVER_14)
constexpr int L = 60, floorT = 113, floorB = 124;
#elif defined(COVER_8)
constexpr int L = 34, floorT = 63, floorB = 70;
#elif defined(COVER_9)
constexpr int L = 39, floorT = 74, floorB = 81;
#elif defined(COVER_13)
constexpr int L = 56, floorT = 105, floorB = 116;
#elif defined(COVER_21)
constexpr int L = 89, floorT = 168, floorB = 186;
#elif defined(COVER_19)
constexpr int L = 81, floorT = 153, floorB = 169;
#else
constexpr int L = 48, floorT = 90, floorB = 99;
#endif
int d[n], left[n], w[n][n], t[n][n], c[n][n];
long long lists, tables;
int best = -10000;

int mod4(int x) {
    return (x % 4 + 4) % 4;
}

// When rows i,j are complete the least residues for the second
// edge are known. A residual degree must fit on the other vertices.
bool rows(int i, int j) {
    int slack = 10 * t[i][j] - 9 * floorB;
    if (slack >= 27) return true; // skip this test
    int u[n], largest = 0, sum = 0;
    for (int k = 0; k < n; ++k)
        if (k != i && k != j) u[k] = d[i] + d[j] - 2 * c[i][j] + 2 * d[k] + c[i][k] + c[j][k];
    for (int k = 0; k < n; ++k)
        if (k != i && k != j) {
            int r = slack;
            for (int l = 0; l < n; ++l)
                if (l != i && l != j && l != k) r -= mod4(u[k] + u[l] - floorB);
            if (r < 0) return false;
            assert(r % 4 == 0);
            largest = std::max(largest, r);
            sum += r;
        }
    return sum % 8 == 0 && 2 * largest <= sum;
}

// B_ij,kl - T_ij - T_kl is common to all three splittings.
int minimum(int i, int j, int k, int l) {
    int residue = c[i][j] + c[i][k] + c[i][l] + c[j][k] + c[j][l] + c[k][l] - 2 * L;
    int low = floorB - std::min({t[i][j] + t[k][l], t[i][k] + t[j][l], t[i][l] + t[j][k]});
    return low + mod4(residue - low);
}

#if defined(COVER_1) || defined(COVER_2) || defined(COVER_4)
// Only for nonnegative site weights. Lift the actual point counts
// and test the inclusion-exclusion interval for every pair.
int actual[n];
bool lifts(int i, int left) {
    if (i == n) return left == 0;
    for (int x = d[i]; x <= std::min(L, left); x += 10) {
        actual[i] = x;
        bool valid = true;
        for (int j = 0; j < i; ++j) {
            int y = actual[j];
            int r = L + 2 * (x + y) - t[i][j];
            assert(r % 5 == 0);
            if (r / 5 < std::max(0, x + y - L) || r / 5 > std::min(x, y)) valid = false;
        }
        if (valid && lifts(i + 1, left - x)) return true;
    }
    return false;
}
#endif

void triples() {
    ++tables;
    int least = 10000;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < i; ++j)
            for (int k = 0; k < j; ++k) {
                int r = t[i][j] + t[i][k] + t[j][k] - 21 * L;
                for (int l = 0; l < n; ++l)
                    if (l != i && l != j && l != k) r -= minimum(i, j, k, l);
                least = std::min(least, r);
            }
#if defined(COVER_1) || defined(COVER_2) || defined(COVER_4)
    if (least >= 0) {
        ++marginal;
        assert(!lifts(0, 5 * L));
    }
#elif defined(COVER_6) || defined(COVER_14)
    if (least >= 0) {
        ++marginal;
        // Normalize the additive labels of B - floorB modulo four.
        // A common shift by two preserves all pair sums.
        bool found = false;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < i; ++j)
                if (t[i][j] == floorT) {
                    int m[4]{};
                    for (int k = 0; k < n; ++k)
                        if (k != i && k != j) {
                            int u = d[i] + d[j] - 2 * c[i][j] + 2 * d[k] + c[i][k] + c[j][k];
                            ++m[mod4(u - floorB / 2)];
                        }
                    for (int a : {0, 2}) {
                        int z = m[a], o = m[a + 1], b = m[a ^ 2], h = m[(a ^ 2) + 1];
                        if (b == 0 && ((z == 8 && o == 2 && h == 0) ||
                                       (z == 2 && o == 7 && h == 1) ||
                                       (z == 2 && o == 5 && h == 3)))
                            found = true;
                    }
                }
        assert(found);
    }
#elif defined(COVER_8)
    if (least >= 0) {
        ++marginal;
        bool special[n]{};
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (i != j && t[i][j] == 70) special[i] = true;
        assert(std::count(special, special + n, true) == 4);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < i; ++j)
                assert(t[i][j] == (special[i] != special[j] ? 63 : special[i] ? 70 : 66));
    }
#elif defined(COVER_13)
    if (least >= 0) {
        ++marginal;
        // All degree residues coincide. The exceptional T values form a matching.
        for (int i = 0; i < n; ++i) {
            assert(d[i] == d[0] && d[i] % 5 == 0);
            int count = 0;
            for (int j = 0; j < n; ++j)
                if (i != j) {
                    assert(t[i][j] == 106 || t[i][j] == 116);
                    count += t[i][j] == 116;
                }
            assert(count == 1);
        }
    }
#elif defined(COVER_21) || defined(COVER_19) || defined(COVER_9)
    assert(least < 0);
#else
    if (least >= 0) {
        bool found = false;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < i; ++j)
                if (t[i][j] == 90) {
                    int u[n];
                    for (int k = 0; k < n; ++k)
                        if (k != i && k != j)
                            u[k] = d[i] + d[j] - 2 * c[i][j] + 2 * d[k] + c[i][k] + c[j][k];
                    bool ok = true;
                    for (int k = 0; k < n; ++k)
                        if (k != i && k != j)
                            for (int l = 0; l < k; ++l)
                                if (l != i && l != j)
                                    if (mod4(u[k] + u[l])) ok = false;
                    if (ok) found = true;
                }
        assert(found);
    }
#endif
    best = std::max(best, least);
}

// Enumerate the excess over the least T entries, in units of five.
void fill(int i, int j) {
    if (i == n) {
        triples();
        return;
    }
    if (j == n) {
        if (left[i]) return;
        for (int k = 0; k < i; ++k)
            if (!rows(k, i)) return;
        fill(i + 1, i + 2);
        return;
    }
    int limit = std::min(left[i], left[j]);
    if (j > i + 1 && d[j] == d[j - 1]) {
        bool interchangeable = true;
        for (int k = 0; k < i; ++k)
            if (w[k][j] != w[k][j - 1]) interchangeable = false;
        if (interchangeable) limit = std::min(limit, w[i][j - 1]);
    }
    for (int a = 0; a <= limit; ++a) {
        w[i][j] = w[j][i] = a;
        left[i] -= a;
        left[j] -= a;
        t[i][j] += 5 * a;
        t[j][i] += 5 * a;
        c[i][j] = c[j][i] = (L + 2 * (d[i] + d[j]) - t[i][j]) / 5;
        fill(i, j + 1);
        left[i] += a;
        left[j] += a;
        t[i][j] -= 5 * a;
        t[j][i] -= 5 * a;
    }
}

void degrees(int i, int sum) {
    if (i < n) {
        for (int a = i ? d[i - 1] : 0; a < 10; ++a) {
            d[i] = a;
            degrees(i + 1, sum + a);
        }
        return;
    }
    if ((sum - 5 * L) % 10) return;
    for (int k = 0; k < n; ++k) {
        int r = 21 * L;
        for (int l = 0; l < n; ++l)
            if (l != k) {
                t[k][l] = floorT + (L + 2 * (d[k] + d[l]) - floorT + 100) % 5;
                r -= t[k][l];
            }
        if (r < 0 || r % 5) return;
        left[k] = r / 5;
    }
    ++lists;
    fill(0, 1);
}

int main() {
    degrees(0, 0);
    std::cout << lists << " degree lists, " << tables << " tables";
    if (tables) std::cout << ", " << best << " best minimum triple slack";
    std::cout << "\n";
#if defined(COVER_1) || defined(COVER_2) || defined(COVER_4) || defined(COVER_8)
    std::cout << marginal << " tables with nonnegative slack\n";
    assert(best == 0);
#ifdef COVER_1
    assert(lists == 7 && tables == 2 && marginal == 2);
#elif defined(COVER_2)
    assert(lists == 64 && tables == 4 && marginal == 4);
#elif defined(COVER_4)
    assert(lists == 116 && tables == 2235 && marginal == 4);
#else
    assert(lists == 1240 && tables == 3 && marginal == 2);
#endif
#elif defined(COVER_6) || defined(COVER_14)
    std::cout << marginal << " tables with nonnegative slack, all excluded labels\n";
#ifdef COVER_6
    assert(lists == 194 && tables == 33 && marginal == 8 && best == 0);
#else
    assert(lists == 196 && tables == 32 && marginal == 16 && best == 4);
#endif
#elif defined(COVER_9)
    assert(lists == 6 && tables == 0);
#elif defined(COVER_13)
    std::cout << marginal << " tables with nonnegative slack\n";
    assert(lists == 1240 && tables == 110 && best == 0 && marginal == 2);
#elif defined(COVER_21)
    assert(lists == 1232 && tables == 21 && best == -8);
#elif defined(COVER_19)
    assert(lists == 342 && tables == 0);
#else
    assert(lists == 344 && tables == 4 && best == 0);
#endif
}
