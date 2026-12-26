// Checks for Overlapping-Triples.md. GNU C++17.
#ifdef NDEBUG
#error "Assertions are part of the proof."
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using namespace std;
using Mask = uint64_t;
int size_of(Mask x) { return __builtin_popcountll(x); }

namespace local {
constexpr int G = 1, R = 2, B = 4, I = 19, J = 28;
using Grid = array<int,10>;
using Line = array<int,5>;
vector<int> pairs, singles;
vector<Line> lines;

template<class A>
bool valid(const A& x, const vector<int>& sets, int i, int c) {
    if (!c || c == B) return true;
    int key = c == G ? I : J, t = sets[i];
    if (!(t & key)) return false;
    if (size_of(t & key) > 1) return true;
    for (int j = 0; j < i; ++j)
        if (x[j] == c && (sets[j] & ~key) == (t & ~key)) return false;
    return true;
}

void make_lines(Line& s, int i) {
    if (i == 5) { lines.push_back(s); return; }
    for (int c : {0,G,R,B}) if (valid(s,singles,i,c)) {
        s[i] = c;
        make_lines(s,i+1);
    }
}

struct Pattern {
    Grid x;
    unsigned used = 0, forbidden = 0;
    int blue = 0;
    vector<Line> best;
};
vector<Pattern> group[6];

void make_grids(Grid& x, int i) {
    if (i < 10) {
        for (int c : {0,G,R,B}) if (valid(x,pairs,i,c)) {
            x[i] = c;
            make_grids(x,i+1);
        }
        return;
    }
    int missing = count(x.begin(),x.end(),0);
    if (missing > 5) return;
    Line blocked{};
    Pattern a{};
    a.x = x;
    for (int k = 0; k < 10; ++k) {
        a.blue += x[k] == B;
        a.used |= unsigned(x[k]) << (3*k);
        for (int j = 0; j < 10; ++j)
            if (!(pairs[k] & pairs[j])) a.forbidden |= unsigned(x[k]) << (3*j);
        for (int j = 0; j < 5; ++j)
            if (!(pairs[k] & singles[j])) blocked[j] |= x[k];
    }
    int best = 6;
    for (const auto& s : lines) {
        int loss = missing;
        for (int j = 0; j < 5; ++j) {
            if (blocked[j] & s[j]) { loss = 7; break; }
            loss += !s[j];
        }
        if (loss > 5 || loss > best) continue;
        if (loss < best) { best = loss; a.best.clear(); }
        if (loss == 3) a.best.push_back(s);
    }
    if (best <= 5) group[best].push_back(a);
}

// The site with five ordinary points is blue if the block is full.
// Each complementary special triple must then use green or red.
bool full_block_impossible(const Grid& x, const Line& s) {
    int reds = 0, greens = 0;
    for (int k = 0; k < 10; ++k) {
        int t = 31 ^ pairs[k], mask = (G|R) & ~x[k];
        for (int j = 0; j < 5; ++j)
            if (!(t & singles[j])) mask &= ~s[j];
        if (!mask) return true;
        reds += mask == R && size_of(t & J) == 1;
        greens += mask == G && size_of(t & I) == 1;
    }
    return reds > 1 || greens > 1;
}

void check() {
    for (int t = 1; t < 32; ++t) {
        if (size_of(t) == 1) singles.push_back(t);
        if (size_of(t) == 2) pairs.push_back(t);
    }
    Line s{};
    Grid x{};
    make_lines(s,0);
    make_grids(x,0);
    for (auto& g : group) cout << g.size() << " ";
    cout << "grids by minimum loss\n";
    int compatible = 0, blocks = 0;
    for (int i = 0; i <= 2; ++i) for (int j = 0; j <= 5-i; ++j)
        for (const auto& a : group[i]) for (const auto& b : group[j]) {
            if (a.forbidden & b.used) continue;
            ++compatible;
            assert(j >= 3);
            assert(b.blue >= (i == 2 ? 3 : 5));
            if (j == 3) {
                assert(!b.best.empty());
                for (const auto& line : b.best) {
                    ++blocks;
                    assert(full_block_impossible(a.x,line));
                }
            }
        }
    cout << compatible << " compatible pairs, " << blocks << " block checks\n";
}
}

namespace global_check {
vector<int> triples;
Mask neighbors[35];
bool seen[16][36][2]{};
int total = 0;

// Every nonempty intersecting family can be relabeled to contain triple 0.
void list(int f, Mask n, int common, Mask left) {
    ++total;
    assert(f <= 15);
    if (!common) assert(f <= 13);
    seen[f][size_of(n)][!!common] = true;
    while (left) {
        int j = __builtin_ctzll(left);
        left &= left-1;
        list(f+1,n|neighbors[j],common&triples[j],left&~neighbors[j]);
    }
}

int choose(int a, int b) {
    int v = 1;
    for (int i = 1; i <= b; ++i) v = v*(a+1-i)/i;
    return v;
}

int shadow(int m, int k) {
    if (!m) return 0;
    assert(k > 0);
    int a = k;
    while (choose(a+1,k) <= m) ++a;
    return choose(a,k-1) + shadow(m-choose(a,k),k-1);
}

void check() {
    for (int t = 1; t < 128; ++t)
        if (size_of(t) == 3) triples.push_back(t);
    for (int i = 0; i < 35; ++i) for (int j = 0; j < 35; ++j)
        if (!(triples[i] & triples[j])) neighbors[i] |= Mask(1)<<j;
    list(1,neighbors[0],triples[0],((Mask(1)<<35)-2)&~neighbors[0]);
    int types = 0;
    for (int f = 1; f <= 15; ++f) for (int n = 1; n <= 35; ++n)
        for (int star : {0,1}) if (seen[f][n][star]) {
            ++types;
            assert(n >= f+3);
            // D for one family after deleting at most 13 intersecting neighbors.
            assert(f-n+min(n,star ? 10 : 13) <= 5);
            for (int z = 0; z <= n; ++z) for (int h = 0; h <= 15; ++h) {
                if (star && z+h > 20) continue;
                if (z+shadow(h,4) > 35) continue;
                int d1 = f-n+z-shadow(z,3);
                int d2 = min({5,f,max(0,h-3)});
                assert(d1+d2 <= 0);
            }
        }
    cout << total << " intersecting families, " << types << " types\n";
}
}

int main() {
    local::check();
    global_check::check();
}
