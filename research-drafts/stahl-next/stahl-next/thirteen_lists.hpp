// Optional listing of all oriented reductions of size at most thirteen.
// Use the same sign convention and offsets as in twelve_deficits.cpp.
// See Thirteen-Structure.md.
#pragma once
long long affordable, small;
int sites13[6][32];
void emit(const Signature &a, const Vec &counts) {
    int k = *max_element(counts.begin(), counts.end());
    if (k > omissionLimit) return;
#ifdef LIST_LARGE
    if (k <= 9) return;
#endif
    ++small;
    int W = 0, S = 0;
    for (int i = 0; i < 15; ++i) W += abs(a[i]);
    for (auto row : blocksOfThree) {
        int u = a[row[0]], v = a[row[1]], w = a[row[2]];
        S += max(abs(v + w) - u, abs(v - w) + u);
    }
    cerr << k << " " << 3 * W + S << " " << W << " " << S;
    Signature check{};
    for (int i = 0; i < 6; ++i) {
        int t = 0;
        for (int j = 0; j < 32; ++j) {
            int x = vertex[0][j / 2];
            bool pos = H[x] + H[x ^ (1 << i)] >= 0;
            x ^= 63 * ((j % 2) ^ !pos);
            for (int z = 0; z < sites13[i][j]; ++z) {
                ++t;
                check = addSite(check, i, x);
                cerr << " " << (i * 64 + (x & ~(1 << i)));
            }
        }
        assert(t == counts[i]);
    }
    assert(check == a);
    cerr << '\n';
}

void inspect(const Signature &a, const Vec &counts) {
    ++affordable;
    emit(a, counts);
}
#ifdef LIST_SLACK
// The two costs in each opposite pair differ by twice the magnitude.
// At level r the entries charge the positive parts of r minus their offsets.
struct Reductions {
    array<array<int, 32>, 6> offsets{};
    Vec counts{};
    void visit(int i, int units, int loss, Signature a) {
        if (i == 6) {
            if (units) return;
            assert(10 <= loss && loss <= 13);
            inspect(a, counts);
            return;
        }
        for (int r = 0; r <= min({units, omissionLimit, 13 - loss}); ++r) {
            int add = 0;
            Signature b = a;
            for (int j = 0; j < 32; ++j) {
                int q = r - offsets[i][j];
                sites13[i][j] = max(q, 0);
                if (q <= 0) continue;
                add += q;
                for (int z = 0; z < q; ++z) b = addSite(b, i, vertex[0][j / 2]);
            }
            if (add > omissionLimit || loss + add > 13) break;
            counts[i] = add;
            visit(i + 1, units - r, loss + add, b);
        }
    }
};
void losses(int d, const Edges &D) {
    ++expanded;
    int freq[6][64]{};
    Vec top{}, next{};
    int need = 3 - d;
    for (int i = 0; i < 6; ++i) {
        for (int j = 0; j < 16; ++j) {
            int v = int(D[i] >> (4 * j) & 15) - 1 + 32, r = mag[i][j];
            ++freq[i][v + r];
            ++freq[i][v - r];
            top[i] = max(top[i], v + r);
        }
        need += top[i] - 32;
        next[i] = freq[i][top[i]];
    }
    assert(need > 0 && need % 2 == 0);
    int paid = 0;
    Vec atTop = top;
    for (int t = need; t > 0; t -= 2) {
        int i = min_element(next.begin(), next.end()) - next.begin();
        paid += next[i];
        if (paid > 13) return;
        top[i] -= 2;
        next[i] += freq[i][top[i]];
    }
    Reductions test;
    for (int i = 0; i < 6; ++i)
        for (int j = 0; j < 16; ++j) {
            int v = int(D[i] >> (4 * j) & 15) - 1 + 32, r = mag[i][j];
            assert((atTop[i] - v - r) % 2 == 0);
            test.offsets[i][2 * j] = (atTop[i] - v - r) / 2;
            test.offsets[i][2 * j + 1] = (atTop[i] - v + r) / 2;
        }
    test.visit(0, need / 2, 0, {});
}

void complete(int d) {
    ++exact;
    if (!Spread::use<13>(d)) expand(0, d, 0, Edges{});
}
#endif
