// Can a union of the indicated stars and triangles leave so few independent
// four-sets? See pair-layers.md and crossing-degree.md.
#ifdef NDEBUG
#error "The checks require assertions"
#endif
#include <algorithm>
#include <bitset>
#include <cassert>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

template<int U> struct Graphs {
    static constexpr int V = U*(U-1)*(U-2)*(U-3)/24;
    using Family = bitset<V>;
    struct Shape {
        int needed, split;  // boundaries between consecutive point labels
        Family forced;
    };
    vector<Shape> shapes[6];
    int size[6]{};
    string row;
    long long calls = 0;
    int queries = 0;

    Graphs() {
        vector<int> sites;
        for (int s = 0; s < (1 << U); ++s)
            if (__builtin_popcount(s) == 4) sites.push_back(s);
        assert(sites.size() == V);
        for (int t : {1, 2, 3, 5}) {
            for (int b = 1; b < (1 << U); ++b) {
                if (__builtin_popcount(b) != min(t, 3)) continue;
                for (int i = 0; i <= U; ++i) {
                    int c = i == U ? 0 : 1 << i;
                    if ((!c) != (t == 5) || (c & b) || (t == 1 && c > b)) continue;
                    Shape a{};
                    auto role = [=](int v) { return 2*((c >> v) & 1) + ((b >> v) & 1); };
                    for (int v = 1; v < U; ++v) {
                        if (role(v) > role(v-1)) a.needed |= 1 << v;
                        if (role(v) != role(v-1)) a.split |= 1 << v;
                    }
                    for (int v = 0; v < V; ++v) {
                        int s = sites[v];
                        if (c ? (c & s) && (b & s) : __builtin_popcount(s & b) >= 2)
                            a.forced.set(v);
                    }
                    int n = a.forced.count();
                    assert(!size[t] || size[t] == n);
                    size[t] = n;
                    shapes[t].push_back(a);
                }
            }
        }
    }

    bool fits(size_t i, int cuts, const Family &covered, int budget) {
        if (budget < 0) return false;
        ++calls;
        if (i == row.size()) return true;
        for (const Shape &a : shapes[row[i]-'0']) {
            if (a.needed & ~cuts) continue;
            int d = (covered & a.forced).count();
            if (d <= budget && fits(i+1, cuts | a.split, covered | a.forced, budget-d))
                return true;
        }
        return false;
    }

    void reject(const string &types, int limit) {
        ++queries;
        row = types;
        int budget = limit-V;
        for (char t : types) {
            assert(string("1235").find(t) != string::npos);
            budget += size[t-'0'];
        }
        assert(!fits(0, 0, {}, budget));
        cout << U << " points " << row << " more than " << limit << " independent sets" << endl;
    }
};

int main(int argc, char **argv) {
    assert(argc == 2 || (argc == 3 && string(argv[2]) == "crossing"));
    ifstream in(argv[1]);
    Graphs<12> small;
    Graphs<13> middle;
    Graphs<14> large;
    string types;
    int u, limit;
    while (in >> u >> types >> limit) {
        if (u == 13) middle.reject(types, limit);
        else if (u == 12) small.reject(types, limit);
        else {
            assert(u == 14);
            large.reject(types, limit);
        }
    }
    assert(in.eof());
    if (argc == 3) {
        assert(middle.queries == 23 && !small.queries && !large.queries);
        cout << "Graph prefixes " << middle.calls << endl;
    } else {
        assert(small.queries == 12 && !middle.queries && large.queries == 21);
        cout << "Graph prefixes " << small.calls << " and " << large.calls << endl;
    }
}
