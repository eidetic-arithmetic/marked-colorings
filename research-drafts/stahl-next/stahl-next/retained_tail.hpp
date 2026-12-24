// Two colors on residual demand. First pack disjoint obstructions,
// then test ordinary lists, then require compatible pools of diversity two.
#pragma once
#include "retained_shapes.hpp"
#include "two_colors.hpp"
#include <numeric>

struct Packing {
    int order[V];
    vector<pair<short,short>> triples[V];
    uint64_t quick = 0, longer = 0;

    Packing() {
        iota(order, order+V, 0);
        auto key = [](int i) { return uint32_t(points[i])*2654435761u; };
        sort(order, order+V, [&](int a, int b) { return key(a) < key(b); });
        for (int i = 0; i < V; ++i) {
            int a = order[i];
            for (int j = i+1; j < V; ++j) {
                int b = order[j];
                if (!disjoint[a][b]) continue;
                for (int k = j+1; k < V; ++k) {
                    int c = order[k];
                    if (disjoint[a][c] && disjoint[b][c]) triples[a].emplace_back(b,c);
                }
            }
        }
    }

    bool rejects(Family f, const Family &twice, int budget) {
        // The two copies and a disjoint site form a triangle.
        for (auto i = twice._Find_first(); i < V; i = twice._Find_next(i)) {
            auto j = (disjoint[i] & f)._Find_first();
            if (j == V) continue;
            f.reset(i).reset(j);
            if (--budget < 0) { ++quick; return true; }
        }
        for (int i : order) if (f[i]) {
            for (auto [j,k] : triples[i]) if (f[j] && f[k]) {
                f.reset(i).reset(j).reset(k);
                if (--budget < 0) { ++quick; return true; }
                break;
            }
        }

        // Pack i-x-j-k-y-i among the unused sites. A missed cycle
        // here is harmless, since the graph test keeps every site.
        if (int(f.count()) < 5*(budget+1)) return false;
        for (auto i = f._Find_first(); i < V; i = f._Find_next(i)) {
            f.reset(i);
            Family a = f & disjoint[i];
            if (a.count() < 2) continue;
            Family second;
            for (auto b = a._Find_first(); b < V; b = a._Find_next(b)) second |= disjoint[b];
            second &= f & ~a;
            bool done = false;
            for (auto j = second._Find_first(); !done && j < V; j = second._Find_next(j)) {
                second.reset(j);
                Family next = second & disjoint[j];
                if (next.none()) continue;
                Family left = a & disjoint[j];
                for (auto k = next._Find_first(); k < V; k = next._Find_next(k)) {
                    Family right = a & disjoint[k];
                    auto x = left._Find_first(), y = right._Find_first();
                    assert(x < V && y < V);
                    if (x == y) {
                        if (left._Find_next(x) < V) x = left._Find_next(x);
                        else if ((y = right._Find_next(y)) == V) continue;
                    }
                    f.reset(x).reset(y).reset(j).reset(k);
                    if (--budget < 0) { ++longer; return true; }
                    done = true;
                    break;
                }
            }
        }
        return false;
    }
};

constexpr int max_sites = N == 12 ? 256 : 320;
struct Tail : TwoColors<max_sites> {
    int site[max_sites];
    uint64_t graphs = 0, survivors = 0, visits = 0;

    bool diverse(const Family &p) {
        for (const Family &s : star) {
            Family outside = p & ~s;
            auto i = outside._Find_first();
            if (i == V || outside._Find_next(i) == V) return false;
        }
        return true;
    }

    // A paid site reduces the pool of its label to sets meeting it.
    // On entry only p can have decreased since its last check.
    bool branch(Set x, Set y, Set z, int k, Family p, Family q, int a, int b) {
        ++visits;
        if (k < 0 || a < 0 || b < 0 || over_budget(x,y,z,k) || !diverse(p)) return false;
        int best = -1, v = -1, side = 0;
        auto scan = [&](const Set &s, int label) {
            for (auto i = s._Find_first(); i < max_sites; i = s._Find_next(i)) {
                int score = 20*(s & adj[i]).count() + (z & adj[i]).count();
                if (score > best) best = score, v = i, side = label;
            }
        };
        scan(x,1);
        scan(y,2);
        if (!side) {
            for (auto i = z._Find_first(); i < max_sites; i = z._Find_next(i)) {
                int d = (z & adj[i]).count();
                if (d > best) best = d, v = i;
            }
            if (v < 0) return true;
            z.reset(v);
            const auto &out = disjoint[site[v]];
            if (branch({}, adj[v]&z, z&~adj[v], k, p&~out, q, a-1,b)) return true;
            if ((p != q || a != b) &&
                branch({}, adj[v]&z, z&~adj[v], k, q&~out, p, b-1,a)) return true;
            return branch({}, {}, z, k-1, p,q,a,b);
        }
        if (side == 2) swap(x,y), swap(p,q), swap(a,b);
        x.reset(v);
        int cost = (x & adj[v]).count();
        if (branch(x & ~adj[v], y | (z & adj[v]), z & ~adj[v], k-cost,
                   p & ~disjoint[site[v]], q, a-1,b)) return true;
        return branch(x,y,z,k-1,p,q,a,b);
    }

    bool passes(const Row &r, int budget, int cap) {
        ++graphs;
        Set all;
        Family earlier;
        int id[V], n = 0;
        assert(r[2].none() && (r[1] & ~star[0]).none() && (r[1] & ~r[0]).none());
        for (int layer : {0,1}) {
            const auto &f = r[layer];
            for (auto i = f._Find_first(); i < V; i = f._Find_next(i)) {
                assert(n < max_sites);
                site[n] = i;
                all.set(n);
                adj[n].reset();
                Family neighbors = disjoint[i] & earlier;
                // All double sites meet at the mark. Hence a second copy
                // only has neighbors in the first layer.
                if (layer) neighbors.set(i);
                for (auto j = neighbors._Find_first(); j < V; j = neighbors._Find_next(j)) {
                    adj[n].set(id[j]);
                    adj[id[j]].set(n);
                }
                if (!layer) earlier.set(i), id[i] = n;
                ++n;
            }
        }
        if (!possible({}, {}, all, budget)) return false;
        ++survivors;
        Family whole;
        whole.set();
        return branch({}, {}, all, budget, whole, whole, cap, cap);
    }
};
