// Cycle completions. See cycle-cover.md and paired-fourteen.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif

// At order 13, point 12 is free. At order 14, 12 and 13 are paired.
#ifdef SEVEN_PAIRS
constexpr bool seven = true;
#else
constexpr bool seven = false;
#endif
constexpr int pairs = seven ? 7 : 6;
constexpr int words = seven ? 720 : 360;
constexpr int sites = seven ? 1232 : 832;
constexpr int maximum = 12;
using Cycles = array<uint64_t, words>;
using History = array<int, 2*pairs>;
using Candidates = array<int, sites>;

alignas(64) Cycles stable[sites];
int points[sites], cost[sites];
uint64_t nodes[maximum+1];

int size_of(int s) { return __builtin_popcount(s); }
int gain(const Cycles &remaining, int i) {
    int n = 0;
    for (int j = 0; j < words; ++j)
        n += __builtin_popcountll(remaining[j] & stable[i][j]);
    return n;
}

void setup() {
    int n = 0;
    for (int k : {4,5}) for (int s = 0; s < (seven ? 16384 : 8192); ++s) {
        if (size_of(s) != k || (s & (s >> 1) & (seven ? 0x1555 : 0x555))) continue;
        assert(n < sites);
        points[n] = s;
        cost[n++] = seven ? 6-k : 7-k-(s >> 12);
    }
    assert(n == sites);
    int m = 0;
    array<int,6> p{0,1,2,3,4,5};
    do {
        if (!seven && p[0] > p[5]) continue;
        for (int b = 0; b < 64; ++b) {
            assert(m < 64*words);
            int edge[7], last = 1<<12;
            for (int i = 0; i < 6; ++i) {
                int x = 2*p[i], side = (b >> i) & 1;
                edge[i] = last | (1 << (x+side));
                last = 1 << (x+1-side);
            }
            edge[6] = last | (1 << (seven ? 13 : 12));
            for (int j = 0; j < sites; ++j) {
                bool ok = true;
                for (int a : edge) if ((points[j] & a) == a) {
                    ok = false;
                    break;
                }
                if (ok) stable[j][m/64] |= uint64_t{1} << (m%64);
            }
            ++m;
        }
    } while (next_permutation(p.begin(),p.end()));
    assert(m == 64*words);
    for (int i = 0; i < sites; ++i) {
        bool quad = size_of(points[i]) == 4;
        int count = seven ? (quad ? 24192 : 13440) : cost[i]*(quad ? 4032 : 3360);
        assert(gain(stable[i],i) == count);
    }
}

// Each endpoint has a bit string of memberships in earlier choices.
// Orient each pair by those strings. Sort choices inside equal pair types.
bool representative(const History &history, int s) {
    int marks[pairs];
    for (int i = 0; i < pairs; ++i) {
        int a = history[2*i], b = history[2*i+1], v = (s >> (2*i)) & 3;
        if (a == b && v == 2) return false;
        if (a > b) {
            swap(a,b);
            if (v) v = 3-v;
        }
        marks[i] = v;
        for (int j = 0; j < i; ++j) {
            int c = history[2*j], d = history[2*j+1];
            if (c > d) swap(c,d);
            if (a == c && b == d && marks[j] < v) return false;
        }
    }
    return true;
}

void search(const Cycles &remaining, int size, int room, int depth,
            const History &history, const Candidates &pool, int n) {
    assert(size > 0);
    ++nodes[depth];
    if (!room) return;
    int value[sites], best[4]{};
    Candidates active;
    int m = 0;
    for (int j = 0; j < n; ++j) {
        int i = pool[j], c = cost[i];
        if (c > room) continue;
        int g = gain(remaining,i);
        if (!g) continue;
        best[c] = max(best[c],g);
        active[m++] = i;
        value[i] = g;
    }
    // An upper bound even when future sites are allowed to overlap.
    int limit[maximum+1]{};
    for (int j = 1; j <= room; ++j)
        for (int c = 1; c <= min(j,3); ++c)
            limit[j] = max(limit[j], best[c]+limit[j-c]);
    if (limit[room] < size) return;
    for (int j = 0; j < m; ++j) {
        int i = active[j], c = cost[i], g = value[i];
        if (g*room < c*size || g+limit[room-c] < size) continue;
        if (!representative(history,points[i])) continue;
        // Choose a maximum gain per unit cost among the covering sites.
        Candidates tail;
        int t = 0;
        for (int k = 0; k < m; ++k) {
            int r = active[k];
            if (r != i && value[r]*c <= g*cost[r]) tail[t++] = r;
        }
        Cycles next;
        for (int k = 0; k < words; ++k) next[k] = remaining[k] & ~stable[i][k];
        History h;
        for (int k = 0; k < 2*pairs; ++k)
            h[k] = 2*history[k]+((points[i] >> k) & 1);
        search(next,size-g,room-c,depth+1,h,tail,t);
    }
}

int main(int argc, char **argv) {
    assert(argc == 1 || (argc == 2 && string(argv[1]) == (seven ? "7" : "12")));
    const int budget = (seven ? 6 : 11)+(argc-1);
    setup();
    Cycles all;
    all.fill(~uint64_t{0});
    Candidates pool;
    for (int i = 0; i < sites; ++i) pool[i] = i;
    search(all,64*words,budget,0,{},pool,sites);
    cout << "Cycle cover, budget " << budget << ", prefixes";
    for (int i = 0; i <= budget; ++i) cout << " " << nodes[i];
    cout << endl;
}
