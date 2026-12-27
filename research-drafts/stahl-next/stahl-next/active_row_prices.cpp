// Price seven-point rows with one through three rainbow triangles.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <unordered_set>

namespace {
using Word = unsigned;
#ifndef RAINBOW_LIMIT
#define RAINBOW_LIMIT 3
#endif
#ifndef MIN_SPECIAL
#define MIN_SPECIAL 0
#endif
constexpr int limit = RAINBOW_LIMIT;
int labels[7][7];

int size(int mask) {
    return __builtin_popcount(static_cast<unsigned>(mask));
}

bool rainbow(int a, int b, int c) {
    return a && b && c && a != b && a != c && b != c;
}

// Encode one representative up to vertex and nonzero color permutations.
Word canonical(int n) {
    assert(n <= 6);
    std::array<int, 4> colors{0, 1, 2, 3};
    Word result = ~0u;
    do {
        int degree[6] = {}, order[6] = {};
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j)
                degree[i] += 1 << (3 * colors[labels[i][j]]);
            int j = i;
            while (j && degree[order[j - 1]] > degree[i]) {
                order[j] = order[j - 1];
                --j;
            }
            order[j] = i;
        }
        int cuts[7] = {}, blocks = 0;
        for (int i = 1; i < n; ++i)
            if (degree[order[i]] != degree[order[i - 1]]) cuts[++blocks] = i;
        cuts[++blocks] = n;
        bool more;
        do {
            Word code = 0;
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < i; ++j)
                    code = 4 * code + colors[labels[order[i]][order[j]]];
            result = std::min(result, code);
            more = false;
            for (int block = 0; block < blocks; ++block) {
                if (std::next_permutation(order + cuts[block], order + cuts[block + 1])) {
                    more = true;
                    break;
                }
            }
        } while (more);
    } while (std::next_permutation(colors.begin() + 1, colors.end()));
    return result;
}

struct Scores {
    int count = 0;
    int direct = -1000000;
    int weighted = -1000000;
};
Scores results[limit + 1][8][22];

void score(int triangles) {
    if (triangles == 0) return;
    int by_color[7][4] = {}, palettes[7] = {}, types[7] = {}, neighbors[7] = {};
    int special = 0, blanks = 0, single[3] = {}, isolated = 0;
    for (int i = 0; i < 7; ++i) {
        for (int j = 0; j < 7; ++j) {
            by_color[i][labels[i][j]] |= 1 << j;
            if (j < i) blanks += !labels[i][j];
        }
        neighbors[i] = 127 ^ by_color[i][0];
        for (int c = 1; c <= 3; ++c)
            if (by_color[i][c]) palettes[i] |= 1 << c;
        types[i] = size(palettes[i]);
        special += types[i] == 3;
        if (types[i] == 1) ++single[__builtin_ctz(palettes[i]) - 1];
        isolated += !types[i];
    }
    if (special < MIN_SPECIAL) return;
    for (int i = 0; i < isolated; ++i) ++*std::min_element(single, single + 3);
    int z = single[0]*single[1] + single[1]*single[2] + single[2]*single[0];
    int p = 0, h = 0, direct_sum = 0, weighted_sum = 0;
    for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j) {
        int common = neighbors[i] & neighbors[j];
        int direct_label = labels[i][j];
        if (!direct_label && types[i] == 2 && types[j] == 2 && palettes[i] != palettes[j]) ++p;
        if (!neighbors[i] || !neighbors[j]) continue;
        bool ordinary = types[i] != 3 && types[j] != 3;
        if (!direct_label && ordinary) {
            for (int c = 1; c <= 3; ++c) if ((palettes[i] & ~palettes[j]) >> c & 1)
                for (int d = 1; d <= 3; ++d) if ((palettes[j] & ~palettes[i]) >> d & 1)
                    if (2 * size(by_color[i][c] & by_color[j][d]) > size(common)) ++h;
        }
        int different = common;
        for (int c = 1; c <= 3; ++c) different ^= by_color[i][c] & by_color[j][c];
        for (int discard = 1; discard <= (ordinary ? 1 : 3); ++discard) {
            int left = types[i] == 3 ? 1 + discard % 3 : __builtin_ctz(palettes[i]);
            int right = types[j] == 3 ? 1 + discard % 3 : __builtin_ctz(palettes[j]);
            int allowed = common;
            if (types[i] == 3) allowed &= ~by_color[i][discard];
            if (types[j] == 3) allowed &= ~by_color[j][discard];
            bool paid = !ordinary && direct_label == discard;
            bool direct = direct_label && !paid;
            bool direct_bit = (direct_label == left) != (direct_label == right);
            int ones = size(allowed & (different ^ by_color[i][left] ^ by_color[j][right]))
                     + (direct && direct_bit);
            int length = size(allowed) + direct;
            if (ordinary && direct) {
                int force = direct_bit ? length - ones : ones;
                direct_sum += 15 * force;
                weighted_sum += 3 * std::min(5 * force, 5 * (length - force) + 4);
            } else {
                int cost = (ordinary ? 15 : 5) * (std::min(ones, length - ones) + paid);
                direct_sum += cost;
                weighted_sum += cost;
            }
        }
    }
    int fixed = 1020*(z-p) + 1200*h - 3000*special
              - 375*special*(special-1) + 3375*special*isolated;
    Scores &record = results[triangles][special][blanks];
    ++record.count;
    record.direct = std::max(record.direct, 200*direct_sum + fixed);
    record.weighted = std::max(record.weighted, 200*weighted_sum + fixed);
}

void extend(int n, int triangles, int word, const int degree[], std::unordered_set<Word>& out) {
    int v = n - 1, color[6] = {}, d = 0;
    for (int i = 0; i < v; ++i) {
        color[i] = word >> (2*i) & 3;
        d += !!color[i];
    }
    // Deleting a minimum-degree vertex always permits this inverse step.
    for (int i = 0; i < v; ++i) {
        if (d > degree[i] + !!color[i]) return;
        if (!color[i]) continue;
        for (int j = 0; j < i; ++j)
            if (rainbow(color[i], color[j], labels[i][j]) && ++triangles > limit) return;
    }
    for (int i = 0; i < v; ++i) labels[i][v] = labels[v][i] = color[i];
    if (n == 7) score(triangles);
    else out.insert(canonical(n));
}
} // namespace

int main() {
    std::unordered_set<Word> previous{0};
    for (int n = 2; n <= 7; ++n) {
        std::unordered_set<Word> next;
        for (Word word : previous) {
            int degree[7] = {}, triangles = 0;
            for (int i = n-2; i >= 0; --i) for (int j = i-1; j >= 0; --j) {
                labels[i][j] = labels[j][i] = word & 3;
                word >>= 2;
                degree[i] += !!labels[i][j];
                degree[j] += !!labels[i][j];
            }
            for (int i = 0; i < n-1; ++i) for (int j = 0; j < i; ++j)
                for (int k = 0; k < j; ++k) triangles += rainbow(labels[i][j], labels[i][k], labels[j][k]);
            for (int add = 0; add < (1 << (2*(n-1))); ++add)
                extend(n, triangles, add, degree, next);
        }
        if (n < 7) std::cout << n << " vertices: " << next.size() << std::endl;
        previous.swap(next);
    }
    for (int t = 1; t <= limit; ++t) for (int r = 0; r <= 7; ++r) for (int d = 0; d <= 21; ++d) {
        Scores entry = results[t][r][d];
        if (entry.count)
            std::cout << t << ' ' << r << ' ' << d << ' ' << entry.count << ' '
                      << entry.direct << ' ' << entry.weighted << '\n';
    }
}
