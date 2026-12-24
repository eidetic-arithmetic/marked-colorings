// Extending a five-edge linear forest. See five-edges.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif

constexpr int limit = 21;
using State = array<int,limit>;
State initial;
int rank_of_sites = 5;
int site[5], edge[5], path_points;
vector<int> cross_all, cross_four;
uint64_t lists;

int weight(int x) { return __builtin_popcount(x); }
int index_of(int bit) { return __builtin_ctz(bit); }

// Endpoints name each other, isolated points name themselves, interiors -1.
bool extend(int pending, const State &other) {
    if (!pending) return true;
    int s = site[index_of(pending)];
    for (int x = s; x; x &= x-1) {
        int a = index_of(x), u = other[a];
        if (u < 0) continue;
        for (int y = x & (x-1); y; y &= y-1) {
            int b = index_of(y), v = other[b];
            if (v < 0 || u == b) continue;
            State next = other;
            next[a] = next[b] = -1;
            next[u] = v;
            next[v] = u;
            int left = 0, e = (1<<a) | (1<<b);
            for (int i = pending; i; i &= i-1)
                if ((site[index_of(i)] & e) != e) left |= i & -i;
            if (extend(left, next)) return true;
        }
    }
    return false;
}

void visit(int depth, int first);

// Off the paths, points with equal earlier memberships are interchangeable.
void extras(int d, int first, int pos, int need) {
    if (!need) {
        if (d == 4) {
            ++lists;
            if (!extend(31, initial)) {
                for (int x : site) cerr << x << " ";
                cerr << endl;
                assert(false);
            }
        } else visit(d+1, first);
        return;
    }
    if (pos + need > limit) return;
    int end = pos+1;
    while (end < limit) {
        bool same = true;
        for (int i = 0; i < d; ++i)
            if (((site[i]>>pos) ^ (site[i]>>end)) & 1) same = false;
        if (!same) break;
        ++end;
    }
    int base = site[d];
    for (int k = 0; k <= min(need,end-pos); ++k) {
        site[d] = base | (((1<<k)-1)<<pos);
        extras(d, first, end, need-k);
    }
    site[d] = base;
}

void visit(int d, int first) {
    const auto &masks = d == 4 ? cross_four : cross_all;
    for (int i = d == 4 ? 0 : first; i < int(masks.size()); ++i) {
        site[d] = masks[i];
        extras(d, i, path_points, rank_of_sites-weight(site[d]));
    }
}

void check(const vector<int> &paths) {
    for (int i = 0; i < limit; ++i) initial[i] = i;
    int k = 0, n = 0;
    for (int len : paths) {
        initial[n] = n+len;
        initial[n+len] = n;
        for (int j = 0; j < len; ++j) {
            if (j) initial[n+j] = -1;
            edge[k++] = 3<<(n+j);
        }
        n += len+1;
    }
    path_points = n;
    cross_all.clear();
    cross_four.clear();
    for (int s = 0; s < 1<<n; ++s) {
        if (weight(s) > 5) continue;
        int cut = 0;
        for (int e : edge)
            cut += (s & e) == e ? -10 : int((s & e) != 0);
        if (cut == 5) cross_all.push_back(s);
        if (cut >= 4) cross_four.push_back(s);
    }
    lists = 0;
    visit(0, 0);
    for (int i : paths) cout << i;
    cout << " " << lists << endl;
}

int main() {
    for (vector<int> paths : vector<vector<int>>{{5},{4,1},{3,2},{3,1,1},
                                                   {2,2,1},{2,1,1,1},{1,1,1,1,1}})
        check(paths);
    rank_of_sites = 3;
    for (int i = 0; i < limit; ++i) initial[i] = i;
    initial[0] = 1;
    initial[1] = 0;
    path_points = 2;
    cross_all = cross_four = {0,1,2};
    lists = 0;
    visit(0,0);
    cout << "One pair and five triples " << lists << endl;
}
