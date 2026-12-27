// Fractional pair inequalities and matching comparisons. Each table is
// valid for every choice of complementary palettes, including deleted edges.
#include <fstream>
struct Prices {
    long long constant, entry[192][8];
    bool reject(const On &deleted) const {
        long long v = constant;
        for (int t = 0; t < 192; ++t) {
            const auto &e = edges[t];
            int a = deleted[t] ? 0 : palette[label[e.x]] & palette[label[e.y]];
            v += entry[t][a];
        }
        return v > 0;
    }
};
vector<Prices> prices;
long long priced;
void read_price_stream(std::istream &f) {
    assert(f);
    char ch;
    while (f >> ch) {
        int scale, fixed, n;
        assert(ch == 'C' && f >> scale >> fixed >> n);
        assert(scale > 0 && scale <= 1000000 && fixed >= 0 && fixed < 64 && n > 0 && n <= 5000);
        int keep = 0;
        for (int i = 0; i < 6; ++i)
            if (fixed >> i & 1) keep |= 3 << (2 * i);
        auto type = [keep](int s) {
            int v = s & ~keep;
            return (s & keep) * 3 + pop(v & (v >> 1) & 0x555);
        };
        // The other pairs can be permuted and their ends freely flipped.
        array<long long, 4> sum[12288]{};
        int frequencies[12288]{};
        for (int s = 0; s < 4096; ++s)
            if (pop(s) == 5) {
                ++frequencies[type(s)];
                sum[type(s)][3] += scale;
            }
        long long penalty = 0;
        for (int i = 0; i < n; ++i) {
            int amount;
            assert(f >> ch >> amount);
            assert(amount > 0 && amount <= 10000000);
            if (ch == 'P') {
                int s, t, j;
                assert(f >> s >> t >> j);
                assert(s >= 0 && s < 4096 && t >= 0 && t < 4096 && pop(s) == 5 && pop(t) == 5);
                assert(!(s & t) && 0 <= j && j < 3);
                sum[type(s)][j] += amount;
                sum[type(t)][j] += amount;
                penalty += amount;
#if defined(CUBE_LIBRARY_90) || defined(PROVE_82)
            } else if (ch == 'T') {
                // The minimum matching retains at most limit misses.
                for (int s : on_sites) sum[type(s)][3] += amount;
                penalty += (long long)limit * amount;
#endif
            } else {
                int j;
                assert(ch == 'M' && f >> j);
                assert(j >= 0 && j < int(matchings.size()));
                const auto &m = matchings[j];
                for (int t = 0; t < 192; ++t)
                    if (!m.on[t]) sum[type(on_sites[t])][3] += amount;
                for (int t = 0; t < 600; ++t)
                    if (m.off[t]) sum[type(off_sites[t])][3] -= amount;
            }
        }
        const int d = 8;
        auto value = [&](int s, int mask) {
            int u = type(s);
            auto &row = sum[u];
            long long best = row[3];
            for (int j = 0; j < 3; ++j)
                if (mask >> j & 1) best = min(best, row[j]);
            assert(frequencies[u] && d % frequencies[u] == 0);
            return best * (d / frequencies[u]);
        };
        Prices pr;
        pr.constant = -d * (penalty + scale * (target - 1));
        for (int s : off_sites) pr.constant += value(s, 7);
        for (int t = 0; t < 192; ++t)
            for (int j = 0; j < 8; ++j) pr.entry[t][j] = value(on_sites[t], j);
        prices.push_back(pr);
    }
    assert(f.eof() && !prices.empty());
}

void read_prices(const char *name) {
    ifstream f(name);
    read_price_stream(f);
}
