// Integer verification of the polynomial estimates in Twelve-Approximation.md.
// Give the file of candidate polynomials on standard input.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;

using wide = __int128_t;
using integer = int64_t;
constexpr int scale = 1000000, eta = 25770, K = 1172;
constexpr int total = 2704156, half = total / 2; // C(24,12)
constexpr int limit = 56;
constexpr integer den = 4782969; // 9^7
constexpr int gamma100[] = {0, 430, 0, 290, 0, 162, 0, 80};

wide up(wide a, wide b) {
    assert(b > 0);
    return a / b + (a % b > 0);
}
wide absolute(wide a) { return a < 0 ? -a : a; }

// Return 10^6 9^7 times the polynomial at t/9.
wide evaluate(const int *p, int t) {
    wide value = 0, power = 1;
    for (int i = 7; i >= 0; --i) {
        value = t * value + p[i] * power;
        power *= 9;
    }
    return value;
}

struct Test {
    int c;
    bool even;
    wide delta[2 * limit + 1], penalty[2 * limit + 1];
    long hits = 0;

    Test(int d, int cost, int lambda, const int *q, const int *r) : c(cost) {
        assert(1 <= d && d <= 7 && d % 2 && 0 <= cost && cost <= K);
        assert(0 <= lambda && lambda <= 3000);
        int g = gamma100[max(d - 2, 1)], h = gamma100[d];
        even = true;
        for (int t = -limit; t <= limit; ++t) {
            wide Q = evaluate(q, t), R = evaluate(r, t);
            auto loss = [&](int y) {
                wide a = wide(scale) * den / 9 * (9 * y - t);
                wide b = wide(cost) * 1000 * (den/81) * (9*y-t) * (9*y-t);
                wide f = wide(lambda) * 50 * den * (y < 0 ? 19 : -1);
                return absolute(a - Q) - b + f;
            };
            // Round the two pointwise bounds upward to multiples of 10^-6.
            wide a = up(absolute(Q), den), b = up(absolute(Q - R), den);
            delta[limit+t] = up(max(loss(1), loss(-1)), den);
            penalty[limit+t] = up(100 * (h*a*a + (g-h)*b*b),
                                  wide(scale) * g * h);
            if (t > 0 && (delta[limit+t] != delta[limit-t] ||
                      penalty[limit+t] != penalty[limit-t])) even = false;
        }
    }
};
vector<Test> tests;

// counts[j][k] stores the subset sums of k of the first j coefficients.
// Only the interval [lo,hi] in each row is current.
int counts[25][13][2*limit+1], lo[25][13], hi[25][13], value[24];
long forms = 0, failed = 0;

void extend(int j) {
    int a = value[j-1];
    for (int k = 1; k <= min(j,12); ++k) {
        int l = lo[j-1][k-1], r = hi[j-1][k-1];
        int old_l = k == j ? 1000 : lo[j-1][k];
        int old_r = k == j ? -1000 : hi[j-1][k];
        lo[j][k] = min(old_l, a+l);
        hi[j][k] = max(old_r, a+r);
        assert(lo[j][k] >= -limit && hi[j][k] <= limit);
        for (int t = lo[j][k]; t <= hi[j][k]; ++t)
            counts[j][k][limit+t] =
                (old_l <= t && t <= old_r ? counts[j-1][k][limit+t] : 0) +
                (l+a <= t && t <= r+a ? counts[j-1][k-1][limit+t-a] : 0);
    }
}

// Frequencies of 9 U epsilon, where epsilon is the signed coordinate
// with largest absolute centered coefficient. Condition on the underlying
// coordinate being present. Complementing leaves U epsilon unchanged.
void signed_counts(int *freq, int bound, int s) {
    bool first = s-24*value[0] >= 24*value[23]-s;
    int a = first ? value[0] : value[23];
    int sum = 0;
    for (int t = -bound; t <= bound; t += 2) {
        int n = 0;
        // Divide the subset enumerator by (1 + y z^a), then include a.
        for (int j = 1; j <= 12; ++j) {
            int k = 12-j, u = (s+t)/2-j*a;
            if (lo[24][k] <= u && u <= hi[24][k])
                n += (j % 2 ? 1 : -1) * counts[24][k][limit+u];
        }
        assert(n >= 0);
        sum += n;
        freq[limit + (first ? -t : t)] = 2*n;
    }
    assert(sum == half);
}

void verify(int s) {
    int peak = max(s - 24*value[0], 24*value[23] - s);
    if (peak > 210) return;
    ++forms;
    int bound = 2*hi[24][12]-s;
    assert(bound <= limit && bound >= 0);
    int freq[2*limit+1], signed_freq[2*limit+1];
    integer distance = 0, sum = 0, second = 0, first = 0;
    for (int t = s%2; t <= bound; t += 2) {
        int n = counts[24][12][limit+(s+t)/2]*(t ? 2 : 1);
        freq[limit+t] = n;
        distance += integer(n)*(9-t)*(9-t);
        first += integer(n)*t;
        second += integer(n)*t*t;
        sum += n;
    }
    assert(sum == total);
    integer L = distance*scale/(81LL*total);
    if (peak <= 128) assert(L >= 146000);
    // E U^2 - E |U| <= ||U|| sqrt(3 eta).
    wide excess = second - 9*first;
    if (excess > 0 && excess*excess*scale > wide(3*eta)*81*total*second)
        return;
    L = max(L, integer(120000));
    bool ready = false;
    for (auto &test : tests) {
        if (!test.even && !ready) {
            signed_counts(signed_freq, bound, s);
            ready = true;
        }
        wide d = 0, b = 0;
        const int *n = test.even ? freq : signed_freq;
        for (int t = test.even ? s%2 : -bound; t <= bound; t += 2) {
            d += n[limit+t]*test.delta[limit+t];
            b += n[limit+t]*test.penalty[limit+t];
        }
        // ((K-c)L-K eta-E Delta) 4 K (L-eta) >= E penalty.
        wide gap = (wide(K-test.c)*L-wide(K)*eta)*total-1000*d;
        if (gap*4*K*(L-eta) >= b*1000000000000LL) {
            ++test.hits;
            return;
        }
    }
    ++failed;
    if (failed <= 100) {
        cerr << "uncovered";
        for (int a : value) cerr << " " << a;
        cerr << "\n";
    }
}

void enumerate(int j, int least, int s, int q) {
    if (j == 24) {
        assert(0 <= s && s <= 12);
        verify(s);
        return;
    }
    int n = 23-j;
    for (int a = least; a <= 9; ++a) {
        int S = s+a, Q = q+a*a;
        if (S+n*a > 12) break;
        if (S+9*n < 0 || Q > 132) continue;
        int gap = max({0, -S, S-12});
        if (gap*gap > n*(132-Q)) continue; // Cauchy on remaining entries
        value[j] = a;
        extend(j+1);
        enumerate(j+1, a, S, Q);
    }
}

int main() {
    int d, cost, lambda;
    while (cin >> d >> cost >> lambda) {
        assert(d % 2 && 1 <= d && d <= 7);
        int q[8] = {}, r[8] = {};
        for (int i = 0; i <= d; ++i) cin >> q[i];
        for (int i = 0; i <= d-2; ++i) cin >> r[i];
        assert(cin);
        for (int i = 0; i < 8; ++i) {
            assert(abs(integer(q[i])) <= 3500000);
            assert(abs(integer(r[i])) <= 3500000);
        }
        tests.emplace_back(d,cost,lambda,q,r);
    }
    assert(!tests.empty());
    for (int j = 0; j <= 24; ++j) counts[j][0][limit] = 1;
    enumerate(0,-8,0,0);
    cout << forms << " forms, " << failed << " uncovered\n";
    cout << "first successes:";
    for (auto &test : tests) cout << " " << test.hits;
    cout << "\n";
    return failed != 0;
}
