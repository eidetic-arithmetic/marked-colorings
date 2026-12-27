// Nick Etz and Jason Gray, with OpenAI assistance.
// Positive integer weights, constant on orbits of the given parts.
// See Pair-Frontier.md.
#pragma once
#include "shift_graph.hpp"
#include <utility>

namespace shift_graph {

template<int N>
struct Weighted : Checker<N> {
    using Set = typename Checker<N>::Set;
    using Checker<N>::conflict;
    using Checker<N>::downset;
    using Checker<N>::upset;
    using Checker<N>::drop;
#define ACTIVE(x,S) for (int x = (S)._Find_first(); x < N; x = (S)._Find_next(x))

    long long calls = 0;
    int cost[N];
    vector<pair<int,int>> load[N];  // for x, list the pairs (y, flow)
    int mass(const Set& S) const {
        int total = 0;
        ACTIVE(i,S) total += cost[i];
        return total;
    }
    void add_flow(int x, int y, int d) {
        for (auto& [z,f] : load[x]) if (z == y) {
            f += d;
            return;
        }
        load[x].emplace_back(y,d);
    }

    // Search for a flow and a set to take. Both are checked below.
    Set search(const Set& S, int need) {
        int a[N], b[N], queue[N], parentX[N], parentY[N], arc[N];
        Set freeX = S, freeY = S;
        int deficit = mass(S), limit = 2*need - deficit;
        ACTIVE(i,S) {
            a[i] = b[i] = cost[i];
            load[i].clear();
        }
        ACTIVE(y,S) {
            while (b[y]) {
                int x = (conflict[y] & freeX)._Find_first();
                if (x == N) break;
                int d = min(a[x],b[y]);
                a[x] -= d;
                b[y] -= d;
                deficit -= d;
                load[x].emplace_back(y,d);
                if (!a[x]) freeX.reset(x);
            }
            if (!b[y]) freeY.reset(y);
        }
        while (deficit >= limit && freeY.any()) {
            Set unusedX = S, reachedY = freeY;
            int head = 0, tail = 0, x = N;
            ACTIVE(y,freeY) {
                queue[tail++] = y;
                parentY[y] = -1;
            }
            while (head < tail) {
                int y = queue[head++];
                Set hit = unusedX & conflict[y];
                x = (hit & freeX)._Find_first();
                if (x < N) {
                    parentX[x] = y;
                    break;
                }
                unusedX ^= hit;
                ACTIVE(i,hit) {
                    parentX[i] = y;
                    for (int j = 0; j < int(load[i].size()); ++j) {
                        auto [z,f] = load[i][j];
                        if (!f || reachedY[z]) continue;
                        reachedY.set(z);
                        assert(tail < N);
                        queue[tail++] = z;
                        parentY[z] = i;
                        arc[z] = j;
                    }
                }
            }
            if (x == N) return reachedY & unusedX;
            int d = a[x], y = parentX[x];
            while (parentY[y] >= 0) {
                int i = parentY[y];
                d = min(d,load[i][arc[y]].second);
                y = parentX[i];
            }
            d = min(d,b[y]);
            assert(d > 0);
            deficit -= d;
            a[x] -= d;
            b[y] -= d;
            if (!a[x]) freeX.reset(x);
            if (!b[y]) freeY.reset(y);
            while (true) {
                y = parentX[x];
                add_flow(x,y,d);
                if (parentY[y] < 0) break;
                x = parentY[y];
                load[x][arc[y]].second -= d;
            }
        }
        return {};
    }

    bool visit(Set S, int need) {
        ++calls;
        if (need <= 0) return true;
        int total = mass(S);
        if (total < need) return false;
        Set take = search(S,need);

        // Verify the flow on two copies of S.
        int flow = 0;
        array<int,N> used{};
        ACTIVE(x,S) {
            int sum = 0;
            for (auto [y,f] : load[x]) {
                assert(0 <= y && y < N && S[y] && conflict[x][y]);
                assert(0 <= f && f <= cost[x]);
                sum += f;
                used[y] += f;
                assert(sum <= cost[x] && used[y] <= cost[y]);
            }
            flow += sum;
        }
        if (2*total - flow < 2*need) return false;

        // Every neighbor of take must send its full capacity to take.
        if (take.any()) {
            assert((take & ~S).none());
            Set neighbors;
            ACTIVE(y,take) neighbors |= conflict[y];
            neighbors &= S;
            assert((take & neighbors).none());
            ACTIVE(x,neighbors) {
                int sum = 0;
                for (auto [y,f] : load[x]) if (take[y]) sum += f;
                assert(sum == cost[x]);
            }
            need -= mass(take);
            S &= ~(take | neighbors);
            if (need <= 0) return true;
            if (mass(S) < need) return false;
        }

        int pivot = -1;
        long long best = -1000000000;
        ACTIVE(x,S) {
            int a = (upset[x] & S).count();
            int b = int((drop[x] & S).count()) - 2*int((downset[x] & S).count());
            long long score = (a+4LL)*(b+5);
            if (score > best) {
                pivot = x;
                best = score;
            }
        }
        assert(pivot >= 0);
        return visit(S & ~drop[pivot], need-mass(S & downset[pivot])) ||
               visit(S & ~upset[pivot], need);
    }

    bool covers(const vector<int>& sites, const vector<vector<int>>& parts,
                const vector<int>& weights, int need) {
        // A zero target builds the shared graph and returns immediately.
        int n = sites.size();
        assert(weights.size() == sites.size() && 2*n <= N);
        assert(this->possible(sites,parts,0));
        Set S;
        for (int x = 0; x < 2*n; ++x) {
            cost[x] = weights[x%n];
            assert(cost[x] > 0);
            if (!conflict[x][x]) S.set(x);
        }
        return visit(S,need);
    }
#undef ACTIVE
};
} // namespace shift_graph
