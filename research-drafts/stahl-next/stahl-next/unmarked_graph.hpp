// Enumerate true pair graphs after ordinary center deletion.
// See independent-gain.md. Vertex sets are masks, site sets are bitsets.
#pragma once
#ifdef NDEBUG
#error "The checks require assertions"
#endif
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

template<int M> struct Unmarked {
    static constexpr int sites = M*(M-1)*(M-2)*(M-3)/24;
    static constexpr int full = (1 << M)-1;
    static int count(int a) { return __builtin_popcount(a); }
    using Family = bitset<sites>;

    struct Shape {
        int type, center, leaves, needed, split;
        Family forced;
    };

    vector<Shape> shapes[6];
    int size[6]{}, amount[6]{}, points[sites]{};
    const Shape *chosen[M]{};
    string row;
    int limit;
    uint64_t calls = 0, survivors = 0;

    Unmarked() {
        int j = 0;
        for (int s = 0; s <= full; ++s) if (count(s) == 4) points[j++] = s;
        assert(j == sites);
        for (int t : {1, 2, 3, 5}) {
            for (int b = 1; b <= full; ++b) if (count(b) == min(t, 3)) {
                for (int v = 0; v <= M; ++v) {
                    int c = v == M ? 0 : 1 << v;
                    if ((!c) != (t == 5) || (c & b) || (t == 1 && c > b)) continue;
                    Shape a{t, c, b, 0, 0, {}};
                    auto role = [=](int i) { return 2*((c >> i) & 1) + ((b >> i) & 1); };
                    for (int i = 1; i < M; ++i) {
                        if (role(i) > role(i-1)) a.needed |= 1 << i;
                        if (role(i) != role(i-1)) a.split |= 1 << i;
                    }
                    for (int i = 0; i < sites; ++i) {
                        int s = points[i];
                        if (c ? (s & c) && (s & b) : count(s & b) >= 2) a.forced.set(i);
                    }
                    assert(!size[t] || int(a.forced.count()) == size[t]);
                    size[t] = a.forced.count();
                    shapes[t].push_back(a);
                }
            }
        }
    }

    struct Graph {
        int adj[M]{}, forbidden[M]{}, centers = 0;
        int neighbors(int mask) const {
            int result = 0;
            for (; mask; mask &= mask-1) result |= adj[__builtin_ctz(mask)];
            return result;
        }

        bool fits(const Shape &a) const {
            int b = a.leaves;
            if (a.center) {
                if (a.type == 3 && (centers & a.center)) return false;
                int v = __builtin_ctz(a.center);
                return !((adj[v] | forbidden[v]) & b) && !(neighbors(b) & b);
            }
            for (int r = b; r; r &= r-1) {
                int v = __builtin_ctz(r);
                if ((adj[v] | forbidden[v]) & b) return false;
            }
            return true;
        }

        void add(const Shape &a) {
            if (a.type == 3) centers |= a.center;
            if (a.center) adj[__builtin_ctz(a.center)] |= a.leaves;
            for (int r = a.leaves; r; r &= r-1) {
                int v = __builtin_ctz(r);
                if (a.center) {
                    adj[v] |= a.center;
                    forbidden[v] |= a.leaves;
                } else adj[v] |= a.leaves ^ (1 << v);
            }
        }

        int extra_three(const Shape &a) const {
            int free = full & ~(neighbors(a.leaves) | a.leaves);
            int best = max(4, count(free));
            // Two exceptional members, with fourth points p and q.
            for (int b = free; b; b &= b-1) {
                int p = b & -b;
                if (neighbors(p) & a.center) continue;
                for (int u = (b ^ p) & ~neighbors(p | a.center); u; u &= u-1) {
                    int mask = p | (u & -u) | a.center;
                    best = max(best, 2 + count(full & ~(mask | neighbors(mask))));
                }
            }
            return best;
        }
    };

    int charge(const Graph &g) const {
        int d[M], s[M+1]{};
        for (int v = 0; v < M; ++v) d[v] = count(g.adj[v]);
        sort(d, d+M);
        for (int i = 0; i < M; ++i) s[i+1] = s[i] + d[i];
        int cost = amount[0]*min(M-8, (3*s[8]+1)/2)
                 + amount[1]*min(2*(M-8), (3*s[6]+1)/2)
                 + amount[2]*min(M-8, s[4]);
        for (size_t i = 0; i < row.size(); ++i)
            if (row[i] == '3') cost += M-4 - g.extra_three(*chosen[i]);
        return cost;
    }

    template<class Visit>
    void search(size_t i, int cuts, const Family &covered, int room, const Graph &g,
                Visit &visit) {
        ++calls;
        if (i == row.size()) {
            int left = sites-int(covered.count());
            if (left <= limit-charge(g)) {
                ++survivors;
                visit(g, ~covered);
            }
            return;
        }
        for (const Shape &a : shapes[row[i]-'0']) {
            if ((a.needed & ~cuts) || !g.fits(a)) continue;
            int spent = (covered & a.forced).count();
            if (spent > room) continue;
            Graph child = g;
            child.add(a);
            chosen[i] = &a;
            search(i+1, cuts | a.split, covered | a.forced, room-spent, child, visit);
        }
    }

    template<class Visit>
    void run(const string &types, int best, int raw, Visit visit) {
        row = types;
        limit = raw;
        fill(amount, amount+6, 0);
        amount[0] = M-7-int(row.size());
        assert(amount[0] >= 0);
        int room = best-sites;
        for (char t : row) {
            assert(string("1235").find(t) != string::npos);
            ++amount[t-'0'];
            room += size[t-'0'];
        }
        if (room >= 0) search(0, 0, {}, room, {}, visit);
    }
};
