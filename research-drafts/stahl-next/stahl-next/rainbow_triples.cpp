// See rainbow-triples.md. Try all ordered pairs of predecessors on nine points.
#include <array>
#include <cstdint>
#include <iostream>

namespace {
constexpr int n = 9;
struct Trace {
    int ordinary, marks, cost;
};
int marks[n], cost[n];
bool split[16][16];
std::uint64_t nodes[n + 1];

// Each recursive call appends to the independent sets of the prefix.
Trace pairs[36], triples[84];
int fours[126];

void visit(int k, int low_i, int low_j, int np, int nt, int nf) {
    ++nodes[k];
    if (k == n) return;
    const int x = 1 << k;
    for (int j = low_j; j < k + 4; ++j) {
        if (k == 0 && j > 1) break; // name the first two marks
        for (int i = j == low_j ? low_i : 0; i < j; ++i) {
            const int pred = (1 << i) | (1 << j);
            const int m = pred & 15, r = pred >> 4, c = (i < 4) + (j < 4);
            bool reject = false;
            for (int z = 0; z < nf; ++z)
                if (!(fours[z] & r)) {
                    reject = true; // independent five
                    break;
                }
            if (reject) continue;

            int f = nf, t = nt, p = np;
            for (int z = 0; z < nt; ++z) {
                if (r & triples[z].ordinary) continue;
                if (c + triples[z].cost <= 3) {
                    reject = true; // independent four of low cost
                    break;
                }
                fours[f++] = x | triples[z].ordinary;
            }
            if (reject) continue;

            for (int z = 0; z < np && !reject; ++z) {
                if (r & pairs[z].ordinary) continue;
                Trace s{x | pairs[z].ordinary, m | pairs[z].marks, c + pairs[z].cost};
                for (int u = 0; u < nt; ++u)
                    if (!(s.ordinary & triples[u].ordinary) && split[s.marks][triples[u].marks]) {
                        reject = true; // disjoint triples taking complementary pairs
                        break;
                    }
                triples[t++] = s;
            }
            if (reject) continue;
            for (int v = 0; v < k; ++v)
                if (!(r & (1 << v)))
                    pairs[p++] = {x | (1 << v), m | marks[v], c + cost[v]};
            marks[k] = m;
            cost[k] = c;
            visit(k + 1, i, j, p, t, f);
        }
    }
}
} // namespace

int main() {
    for (int a = 0; a < 16; ++a)
        for (int b = 0; b < 16; ++b)
            for (int z : {3, 5, 6, 9, 10, 12})
                if (!(a & z) && !(b & (15 ^ z))) split[a][b] = true;
    visit(0, 0, 1, 0, 0, 0);
    for (int i = 0; i <= n; ++i)
        std::cout << i << " ordinary vertices: " << nodes[i] << '\n';
    return nodes[n] != 0;
}
