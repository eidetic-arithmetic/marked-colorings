// Nick Etz and Jason Gray, with OpenAI assistance.
// Two-color union checker. See Seven-Point-Traces.md.
#pragma once
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <vector>

namespace shift_graph {
using namespace std;
inline int weight(int x) { return __builtin_popcount(x); }

// Capacity counts both copies of every site, including repetitions.
template<int N>
struct Checker {
using Set = bitset<N>;
using Matching = array<short, N>;
#define MEMBERS(x,S) for (int x = (S)._Find_first(); x < N; x = (S)._Find_next(x))

int n;
long long nodes = 0;
Set conflict[N], downset[N], upset[N], drop[N];
int opposite(int x) { return x < n ? x+n : x-n; }


// Produce a matching of two copies of S. Its value is checked separately.
// A successful alternating search augments the matching. On failure return
// the vertices reached on the starting side minus those on the other side.
Set search_matching(const Set& S, Matching& match, int target) {
    Set freeX = S, freeY = S;
    Matching mate;
    MEMBERS(y, S) {
        int x = match[y];
        if (x >= 0 && S[x]) {
            freeX.reset(x);
            freeY.reset(y);
            mate[x] = y;
        } else {
            match[y] = -1;
        }
    }
    MEMBERS(y, freeY) {
        int x = (conflict[y] & freeX)._Find_first();
        if (x < N) {
            match[y] = x;
            mate[x] = y;
            freeX.reset(x);
            freeY.reset(y);
        }
    }
    int bound = 2*target - int(S.count());
    int next[N], queue[N];
    while (int(freeX.count()) >= bound && freeY.any()) {
        Set unusedX = S;
        int head = 0, tail = 0;
        MEMBERS(y, freeY) queue[tail++] = y;
        bool success = false;
        while (head < tail) {
            int y = queue[head++];
            Set hit = unusedX & conflict[y];
            int s = (hit & freeX)._Find_first();
            if (s < N) {
                freeX.reset(s);
                next[s] = y;
                while (true) {
                    int t = next[s];
                    mate[s] = t;
                    if (freeY[t]) {
                        freeY.reset(t);
                        match[t] = s;
                        break;
                    }
                    int q = match[t];
                    match[t] = s;
                    s = q;
                }
                success = true;
                break;
            }
            unusedX ^= hit;
            MEMBERS(x, hit) {
                next[x] = y;
                assert(tail < N);
                queue[tail++] = mate[x];
            }
        }
        if (!success) {
            Set reached;
            for (int j = 0; j < tail; ++j) reached.set(queue[j]);
            return reached & unusedX;
        }
    }
    return {};
}

// Does the remaining induced graph admit a sufficiently large independent set?
bool possible(Set S, int target, Matching mat) {
    ++nodes;
    int size = S.count();
    if (target <= 0) return true;
    if (size < target) return false;
    Set take = search_matching(S, mat, target);

    // Check the matching on the double cover. Each vertex outside an independent set
    // can count at most twice toward the matched endpoints.
    Set matched;
    MEMBERS(y, S) {
        int x = mat[y];
        if (x < 0) continue;
        assert(x < N && S[x] && conflict[y][x] && !matched[x]);
        matched.set(x);
    }
    if (2*size - int(matched.count()) < 2*target) return false;

    // Check the independent set "take" and the injection of its neighbors
    // into "take". Then there is an optimum containing every vertex in it.
    if (take.any()) {
        assert((take & ~S).none());
        Set neighbors, witnesses;
        MEMBERS(x, take) {
            neighbors |= conflict[x];
            if (mat[x] >= 0) {
                assert(!witnesses[mat[x]]);
                witnesses.set(mat[x]);
            }
        }
        neighbors &= S;
        assert((take & neighbors).none() && witnesses == neighbors);
        S &= ~(take | neighbors);
        target -= int(take.count());
        if (target <= 0) return true;
        if (int(S.count()) < target) return false;
    }

    int pivot = -1;
    long long best = -1000000000;
    MEMBERS(x, S) {
        // Heuristic only. Favor a large reduction on both branches.
        int a = (upset[x] & S).count();
        int b = int((drop[x] & S).count()) - 2*int((downset[x] & S).count());
        long long score = (a+4LL)*(b+5);
        if (score > best) {
            pivot = x;
            best = score;
        }
    }
    assert(pivot >= 0);
    int gain = (downset[pivot] & S).count();
    return possible(S & ~drop[pivot], target-gain, mat) ||
           possible(S & ~upset[pivot], target, mat);
}


// Q can repeat sites. Use a partition under which Q, including all
// multiplicities, is invariant. Parts list the one-bit masks of their points.
bool possible(const vector<int>& Q, const vector<vector<int>>& parts, int target) {
    return possible_slots(Q,Q,parts,target);
}

// Red and blue may represent a slot by different sites. The caller
// supplies the shift reduction. See Flexible-Triple.md for the slot proof.
bool possible_slots(const vector<int>& red, const vector<int>& blue,
                    const vector<vector<int>>& parts, int target) {
    assert(red.size()==blue.size());
    n = red.size();
    assert(2*n <= N);
    Set S;
    for (int base : {0,n}) {
        const auto& Q=base ? blue : red;
        Set side;
        for (int i = base; i < base+n; ++i) side.set(i);
        for (int i = base; i < base+n; ++i)
            conflict[i] = downset[i] = upset[i] = side;
        for (auto part : parts) {
            if (base) reverse(part.begin(),part.end());
            int prefix = 0;
            for (int b : part) {
                prefix |= b;
                Set ge[13], le[13];
                int w = weight(prefix);
                for (int i = base; i < base+n; ++i)
                    ge[weight(prefix & Q[i-base])].set(i);
                for (int j = 0; j <= w; ++j)
                    le[j] = ge[j] | (j ? le[j-1] : Set());
                for (int j = w-1; j >= 0; --j) ge[j] |= ge[j+1];
                for (int i = base; i < base+n; ++i) {
                    int d = weight(prefix & Q[i-base]);
                    conflict[i] &= le[w-d];
                    downset[i] &= ge[d];
                    upset[i] &= le[d];
                }
            }
        }
        for (int i = base; i < base+n; ++i) {
            if (!conflict[i][i]) S.set(i);
            conflict[i].set(opposite(i));
            drop[i] = conflict[i] | downset[i];
            MEMBERS(j, downset[i]) drop[i].set(opposite(j));
        }
    }
    Matching mat;
    mat.fill(-1);
    return possible(S, target, mat);
}
#undef MEMBERS
};
} // namespace shift_graph
