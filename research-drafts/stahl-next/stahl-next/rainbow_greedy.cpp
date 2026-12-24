// The eleven ordinary vertices after taking one greedy group.
// See rainbow-greedy.md. No solver or data files are required.
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>

namespace {
constexpr int n = 11, marks = 4, runs = 10;
constexpr int choices = (n + marks - 1) * (n + marks - 2) / 2;
constexpr int all = (1 << runs) - 1;
using Mask = std::bitset<choices>;
struct Pair { int i, j, ordinary; };
Pair pred[choices];
Mask hits[1 << n];
int taken[n + marks];   // bits for four singletons then six doubles
std::uint64_t nodes[n + 1];

// Masks of independent sets on the prefix. Children append to the lists.
int pairs[n * n], triples[n * n * n];

void visit(int k, int low, int np, int nt, Mask allowed,
           int once, int twice, int thrice, int four) {
    ++nodes[k];
    if (k == n) return;
    const int end = k ? (marks + k) * (marks + k - 1) / 2 : 1;
    for (int h = low; h < end; ++h) {
        if (!allowed.test(h)) continue;
        const auto [i, j, r] = pred[h];
        const int take = all ^ (taken[i] | taken[j]);
        if (take & four) continue;
        const int a = once | take, b = twice | (take & once);
        const int c = thrice | (take & twice), d = four | (take & thrice);
        if ((k == 7 && a != all) || (k == 8 && b != all) ||
            (k == 9 && c != all) || (k == 10 && d != all)) continue;

        // Every later pair of predecessors must hit each new independent four.
        const int bit = 1 << k;
        Mask next = allowed;
        if (k + 1 < n) {
            for (int z = 0; z < nt; ++z)
                if (!(r & triples[z])) next &= hits[bit | triples[z]];
            if (next.none()) continue;
        }
        int p = np, t = nt;
        for (int z = 0; z < np; ++z)
            if (!(r & pairs[z])) triples[t++] = bit | pairs[z];
        for (int z = 0; z < k; ++z)
            if (!(r & (1 << z))) pairs[p++] = bit | (1 << z);
        taken[marks + k] = take;
        visit(k + 1, h, p, t, next, a, b, c, d);
    }
}
} // namespace

int main() {
    for (int i = 0; i < marks; ++i) taken[i] = 1 << i;
    int h = 0;
    for (int j = 1; j < n + marks - 1; ++j) {
        for (int i = 0; i < j; ++i, ++h) {
            if (j < marks) {
                taken[i] |= 1 << (marks + h);
                taken[j] |= 1 << (marks + h);
            }
            pred[h] = {i, j, ((1 << i) | (1 << j)) >> marks};
            for (int s = 0; s < (1 << n); ++s)
                if (s & pred[h].ordinary) hits[s].set(h);
        }
    }
    // Give singleton runs one initial credit so all ten targets are four.
    Mask initial;
    initial.set();
    visit(0, 0, 0, 0, initial, (1 << marks) - 1, 0, 0, 0);
    for (int k = 0; k <= n; ++k)
        std::cout << k << " ordinary vertices: " << nodes[k] << '\n';
    return nodes[n] != 0;
}
