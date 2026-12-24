// Necessary conditions on several future completions, using forced
// extensions and their overlap on the current single demands.
#pragma once
#include "retained_shapes.hpp"

struct GroupPrices {
    static constexpr int gap = N-8, triple_size = N-3;
    static constexpr int c0 = 13*N-69, c1 = (N-2)*(N-3)/2 + 9*N-52;
    static constexpr int c2 = regular_size - (N-7)*(N-8)/2;

    struct Quote {
        Family forced;
        int ceiling;
    };
    // One edge, two-edge star, triangle, three-edge star.
    static constexpr int groups = N*(N-1)/2 + N*(N-1)*(N-2)/2
        + N*(N-1)*(N-2)/6 + N*(N-1)*(N-2)*(N-3)/6;
    Quote table[groups];
    int waste[N][N];

    static const Family &pair_sites(int x, int y) {
        return extensions[(1<<x) | (1<<y)];
    }

    bool possible(const Row &r, int left, int target, int top, int previous,
                  const Family &last, const Family &forbidden, int four_from = N) {
        int quota = (target+left-1)/left;
        if (quota <= c0-gap) return true;
        int degree[N], high = 0;
        for (int x = 0; x < N; ++x) {
            degree[x] = (star[x] & r[0]).count();
            if (x < four_from) high = max(high, degree[x]);
        }
        int best = min({previous, c0, max(c0-gap, high+3)});
        if (best >= quota) return true;

        int low = max(min(quota, c0+1), target-(left-1)*previous);
        int room = top-low, count = 0;
        Family lost = last & ~r[0];
        auto add = [&](const Family &forced, int bound) {
            if (bound < low) return;
            bound = min(bound, previous-int((forced & lost).count()));
            if (bound < low) return;
            best = max(best, bound);
            assert(count < groups);
            table[count++] = {forced, bound};
        };

        // The two possible allowances at a single pair and at a
        // two-edge star, with the degree test on the larger option.
        for (int x = 0; x < N; ++x) for (int y = 0; y < x; ++y) {
            const Family &h = pair_sites(x,y);
            int paid = (h & forbidden).any() ? V : int((h & ~r[0]).count());
            waste[x][y] = waste[y][x] = paid;
            int center = max(x < four_from ? degree[x] : 0, y < four_from ? degree[y] : 0);
            int large = min(min(top,c1)-paid, center+2);
            add(h, max(large, min(top,c1-2*gap)-paid));
        }
        for (int x = 0; x < N; ++x) {
            int eligible[N], n = 0;
            for (int y = 0; y < N; ++y) if (y != x && waste[x][y] <= room)
                eligible[n++] = y;
            for (int i = 0; i < n; ++i) for (int j = 0; j < i; ++j) {
                int a = eligible[i], b = eligible[j];
                if (waste[x][a]+waste[x][b] > room+triple_size) continue;
                Family two = pair_sites(x,a) | pair_sites(x,b);
                int paid = (two & ~r[0]).count();
                if (paid > room) continue;
                int large = x < four_from ? min(min(top,c2)-paid, degree[x]+2) : 0;
                add(two, max(large, min(top,c2-gap)-paid));

                if ((four_from == N || top >= regular_size) && a < x && waste[a][b] <= room) {
                    Family triangle = two | pair_sites(a,b);
                    add(triangle, top-int((triangle & ~r[0]).count()));
                }
                if (degree[x]+N-4 < low || (x >= four_from && top < regular_size)) continue;
                for (int l = 0; l < j; ++l) {
                    int c = eligible[l];
                    if (paid+waste[x][c] > room+2*triple_size-1) continue;
                    Family three = two | pair_sites(x,c);
                    // Four exceptions force the entire leaf triple.
                    if (x >= four_from) three |= extensions[(1<<a)|(1<<b)|(1<<c)];
                    add(three, min(top-int((three & ~r[0]).count()), degree[x]+N-4));
                }
            }
        }
        if (best < quota) return false;
        if (best+(left-1)*c0 >= target) return true;
        Family singles = r[0] & ~r[1];
        for (int i = 0; i < count; ++i) {
            int a = table[i].ceiling;
            if (a < quota) continue;
            int next = (target-a+left-2)/(left-1);
            Family paid = table[i].forced & singles;
            for (int j = 0; j < count; ++j) {
                int b = table[j].ceiling;
                if (next <= b && b <= a && int((paid & table[j].forced).count()) <= b-next)
                    return true;
            }
        }
        return false;
    }
};
