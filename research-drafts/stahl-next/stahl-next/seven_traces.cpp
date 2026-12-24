// The seven-point case with three marks. See seven-traces.md.
#ifdef NDEBUG
#error "The checks require assertions."
#endif
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

constexpr int D = 127, U = 2047;
constexpr int outside[] = {3,12,5,10,9,6, 1,2,4,8};
constexpr int max_words = 192;
using Sites = uint64_t;
constexpr Sites all = (Sites(1)<<35)-1;
using Lists = array<Sites,4>;
int triple[35];
Sites disjoint_from[35];
vector<int> observed[10][35], next_trace[U+1], fours;

int size_of(int a) { return __builtin_popcount(a); }

void prepare() {
    int n = 0;
    for (int s = 0; s <= D; ++s) if (size_of(s) == 3) triple[n++] = s;
    assert(n == 35);
    for (int i = 0; i < 35; ++i) for (int j = 0; j < 35; ++j)
        if (!(triple[i] & triple[j])) disjoint_from[i] |= Sites(1)<<j;

    // Which triples and four-sets does a five-set avoid?
    for (int i = 0; i < 10; ++i) for (int j = 0; j < 35; ++j) {
        int site = (outside[i]<<7) | (i < 6 ? triple[j] : D ^ triple[j]);
        assert(size_of(site) == 5);
        for (int s = U ^ site; s; s = (s-1) & (U ^ site))
            if (size_of(s) == 3 || size_of(s) == 4) observed[i][j].push_back(s);
    }
    for (int s = 0; s <= U; ++s) if (size_of(s) == 4) {
        fours.push_back(s);
        for (int b = U ^ s; b; b = (b-1) & (U ^ s)) if (size_of(b) == 3) {
            next_trace[s].push_back(b);
            next_trace[b].push_back(s);
        }
    }
}

struct Word {
    int block[4]{};
    Lists pair{}, single{};

    void read() {
        string text;
        cin >> text;
        assert(cin && text.size() == 7);
        for (int p = 0; p < 7; ++p) {
            int c = text[p]-'0';
            assert(0 <= c && c < 4);
            block[c] |= 1<<p;
        }
        for (int c = 0; c < 4; ++c) for (int j = 0; j < 35; ++j) {
            // A pair of H with triple j, or a point with its complement.
            if (!(block[c] & ~triple[j])) pair[c] |= Sites(1)<<j;
            if (!(block[c] & triple[j])) single[c] |= Sites(1)<<j;
        }
    }
};
vector<Word> words;

Lists forced(const Lists &a) {
    return {all & ~(a[1]|a[2]|a[3]), all & ~(a[0]|a[2]|a[3]),
            all & ~(a[0]|a[1]|a[3]), all & ~(a[0]|a[1]|a[2])};
}

bool remove_names(Lists &a, const Lists &bad) {
    Lists old = a;
    for (int c = 0; c < 4; ++c) a[c] &= ~bad[c];
    return old != a;
}

struct Placement {
    Lists lists[10]{};
    int count;

    // First count pairs, then all four single points.
    Placement(const int labels[], int count) : count(count) {
        for (int i = 6; i < 10; ++i) lists[i].fill(all);
        for (int i = 0; i < count; ++i) {
            auto &w = words[labels[i]];
            lists[i] = w.pair;
            for (int j = 6; j < 10; ++j) if (outside[i] & outside[j])
                for (int c = 0; c < 4; ++c) lists[j][c] &= w.single[c];
        }
    }

    bool propagate() {
        bool changed;
        do {
            changed = false;
            for (int i = 0; i < 10; ++i) {
                if (count <= i && i < 6) continue;
                const Lists &a = lists[i];
                if ((a[0]|a[1]|a[2]|a[3]) != all) return false;
                Lists f = forced(a);
                if (!(f[0]|f[1]|f[2]|f[3])) continue;
                if (i < 6) {
                    if ((i^1) < count) {
                        Lists bad{};
                        for (int c = 0; c < 4; ++c)
                            for (Sites b = f[c]; b; b &= b-1)
                                bad[c] |= disjoint_from[__builtin_ctzll(b)];
                        changed |= remove_names(lists[i^1],bad);
                    }
                    for (int j = 6; j < 10; ++j) if (!(outside[i] & outside[j]))
                        changed |= remove_names(lists[j],f);
                } else {
                    for (int j = 0; j < count; ++j) if (!(outside[i] & outside[j]))
                        changed |= remove_names(lists[j],f);
                }
            }
        } while (changed);
        return true;
    }

    // Use only singleton lists to witness names in complements.
    bool contradiction() const {
        assert(count == 6);
        int seen[U+1]{};
        for (int i = 0; i < 10; ++i) {
            Lists f = forced(lists[i]);
            for (int c = 0; c < 4; ++c)
                for (Sites b = f[c]; b; b &= b-1)
                    for (int t : observed[i][__builtin_ctzll(b)]) seen[t] |= 1<<c;
        }

        // Each bit omits one of the four names. Keep this bit fixed
        // throughout the search of a connected component.
        int done[U+1]{}, queue[495];
        for (int root : fours) if (size_of(seen[root]) >= 3) {
            for (int bit : {1,2,4,8}) {
                if ((seen[root] | bit) != 15 || (done[root] & bit)) continue;
                int n = 1;
                queue[0] = root;
                done[root] |= bit;
                for (int i = 0; i < n; ++i) for (int t : next_trace[queue[i]]) {
                    if ((seen[t] | bit) != 15 || (done[t] & bit)) continue;
                    if (size_of(t) == 4)
                        for (int j = 0; j < n; ++j)
                            if (size_of(queue[j]) == 4 && !(queue[j] & t)) return true;
                    assert(n < 495);
                    queue[n++] = t;
                    done[t] |= bit;
                }
            }
        }
        return false;
    }
};

struct Split {
    int x,y;
    bitset<max_words> cross;

    bool extend(int z) const {
        int killed = 0;
        for (int c = 0; c < 4; ++c) {
            int common = words[x].block[c] & words[y].block[c] & words[z].block[c];
            if (size_of(common) >= 2) ++killed;
        }
        if (killed >= 2) return false;
        int labels[] = {x,y,z};
        return Placement(labels,3).propagate();
    }

    bool compatible(const Split &b) const {
        return cross[b.x] && cross[b.y] && b.cross[x] && b.cross[y];
    }
};

void check(int row, int n) {
    words.assign(n,{});
    for (auto &w : words) w.read();
    vector<Split> splits;
    for (int x = 0; x < n; ++x) for (int y = x; y < n; ++y) {
        int labels[] = {x,y};
        if (!Placement(labels,2).propagate()) continue;
        Split a{x,y,{}};
        for (int z = 0; z < n; ++z) if (a.extend(z)) a.cross.set(z);
        if (a.cross.any()) splits.push_back(a);
    }

    uint64_t triples = 0, chains = 0;
    for (int i = 0; i < int(splits.size()); ++i) {
        const auto &a = splits[i];
        vector<int> earlier;
        for (int j = 0; j <= i; ++j)
            if (a.compatible(splits[j])) earlier.push_back(j);
        for (int j : earlier) for (int k : earlier) if (k <= j) {
            const auto &b = splits[j], &c = splits[k];
            if (!b.compatible(c)) continue;
            ++triples;
            // After ordering the splits and orienting the first two,
            // allow both orientations of the third.
            for (int t = 0; t < 2; ++t) {
                int labels[] = {a.x,a.y,b.x,b.y,t ? c.y : c.x,t ? c.x : c.y};
                Placement p(labels,6);
                if (!p.propagate()) continue;
                ++chains;
                assert(p.contradiction());
            }
        }
    }
    cout << row << " words " << n << " splits " << splits.size()
         << " triples " << triples << " chains " << chains << endl;
}

int main() {
    prepare();
    for (int row = 1; row <= 21; ++row) {
        int n;
        cin >> n;
        assert(cin && 0 < n && n <= max_words);
        check(row,n);
    }
    string extra;
    assert(!(cin >> extra));
}
