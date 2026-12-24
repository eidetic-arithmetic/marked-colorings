// Exact vertex deletion to a two-coloring, also allowing singleton lists.
// See eleven.md. GNU C++17 supplies the bitset iteration operations.
#pragma once
#ifdef NDEBUG
#error "The assertions are part of the proof."
#endif
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <utility>

template<std::size_t M>
struct TwoColors {
    using Set = std::bitset<M>;
    std::array<Set, M> adj{};
    uint64_t calls = 0;

    // Consume disjoint one-edge paths with equal prescribed colors.
    bool edges(Set &x, int &k) const {
        for (auto i = x._Find_first(); i < M; i = x._Find_next(i)) {
            Set other = x & adj[i];
            if (other.any()) {
                if (--k < 0) return true;
                x.reset(i).reset(other._Find_first());
            }
        }
        return false;
    }

    // Consume paths x-z-z-x with distinct endpoints of equal color.
    bool paths(Set &x, Set &z, int &k) const {
        if (x.none()) return false;
        Set candidates;
        for (auto i = x._Find_first(); i < M; i = x._Find_next(i)) candidates |= adj[i];
        candidates &= z;
        for (auto i = candidates._Find_first(); i < M; i = candidates._Find_next(i)) {
            Set next = adj[i] & candidates;
            if (next.none()) continue;
            auto a = (adj[i] & x)._Find_first();
            if (a == M) continue;
            for (auto j = next._Find_first(); j < M; j = next._Find_next(j)) {
                auto b = (adj[j] & x)._Find_first();
                if (b == M || a == b) continue;
                if (--k < 0) return true;
                x.reset(a).reset(b);
                candidates.reset(i).reset(j);
                z.reset(i).reset(j);
                break;
            }
        }
        return false;
    }

    bool over_budget(Set x, Set y, Set z, int k) const {
        if (edges(x, k) || edges(y, k)) return true;
        // Two-edge paths between opposite prescribed colors.
        if (x.any() && y.any()) {
            for (auto i = z._Find_first(); i < M; i = z._Find_next(i)) {
                Set a = x & adj[i], b = y & adj[i];
                if (a.any() && b.any()) {
                    if (--k < 0) return true;
                    x.reset(a._Find_first());
                    y.reset(b._Find_first());
                    z.reset(i);
                }
            }
        }
        return paths(x, z, k) || paths(y, z, k);
    }

    // X and Y have opposite singleton lists. Z can take either color.
    bool possible(Set X, Set Y, Set Z, int k) {
        ++calls;
        if (k < 0 || over_budget(X, Y, Z, k)) return false;
        int best = -1, side = 0;
        std::size_t v = 0;
        auto scan = [&](const Set &s, int label) {
            for (auto i = s._Find_first(); i < M; i = s._Find_next(i)) {
                // Branching order only.
                int score = 20 * (s & adj[i]).count() + (Z & adj[i]).count();
                if (score > best) {
                    best = score;
                    v = i;
                    side = label;
                }
            }
        };
        scan(X, 1);
        scan(Y, 2);
        if (!side) {
            // Color symmetry when there are no prescribed vertices.
            for (auto i = Z._Find_first(); i < M; i = Z._Find_next(i)) {
                int degree = (Z & adj[i]).count();
                if (degree > best) best = degree, v = i;
            }
            if (best <= 1) return true;
            Z.reset(v);
            return possible(adj[v] & Z, {}, Z & ~adj[v], k)
                || possible({}, {}, Z, k - 1);
        }
        if (side == 2) std::swap(X, Y);
        X.reset(v);
        const Set &a = adj[v];
        int forced = (a & X).count();
        // Keep v, deleting all same-color neighbors and prescribing
        // the opposite color on all its flexible neighbors. Or delete v.
        if (possible(X & ~a, Y | (a & Z), Z & ~a, k - forced)) return true;
        if (!forced && (a & Z).none()) return false;  // keeping v was free
        return possible(X, Y, Z, k - 1);
    }
};
