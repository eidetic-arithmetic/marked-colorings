// Nick Etz and Jason Gray, with OpenAI assistance.
// g++ -std=c++17 -O3 -march=native support_seven.cpp -o /tmp/support_seven
// Run with assertions enabled. See Seven-Point-Traces.md.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>
using namespace std;

namespace {
constexpr int N = 2 * 792;
using Set = bitset<N>;
using Matching = array<short, N>;
using Mask = uint64_t;
#define MEMBERS(x,S) for (int x = (S)._Find_first(); x < N; x = (S)._Find_next(x))

int n, goal;
long long nodes, largest;
int games;
Set conflict[N], downset[N], upset[N], drop[N];
int opposite(int x) { return x < n ? x+n : x-n; }
int weight(int x) { return __builtin_popcount(x); }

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

// Transpositions preserving the sites outside green.
vector<vector<int>> groups(const vector<int>& Q, const array<int,128>& green) {
    vector<vector<int>> result;
    int remaining = 4095;
    while (remaining) {
        int a = remaining & -remaining;
        vector<int> part{a};
        remaining ^= a;
        for (int v = remaining; v; v &= v-1) {
            int b = v & -v;
            bool same = true;
            for (int x : Q) {
                if (bool(x&a) != bool(x&b) && green[(x^a^b)&127]) {
                    same = false;
                    break;
                }
            }
            if (same) {
                part.push_back(b);
                remaining ^= b;
            }
        }
        result.push_back(part);
    }
    return result;
}

void check_game(const array<int,128>& green) {
    vector<int> Q;
    for (int i = 0; i < 4096; ++i)
        if (weight(i) == 5 && !green[i&127]) Q.push_back(i);
    auto parts = groups(Q, green);
    n = Q.size();
    assert(2*n <= N);
    goal = n-89;
    Set S;
    for (int base : {0,n}) {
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
    long long start = nodes;
    assert(!possible(S, goal, mat));
    largest = max(largest, nodes-start);
    ++games;
}

// No winning singleton. Winning pairs form a star, the empty graph,
// or a triangle. Enumerate all admissible families of winning triples,
// skipping only images under permutations preserving the winning pairs.
void enumerate(const vector<int>& pairs) {
    vector<int> triples;
    for (int i = 0; i < 128; ++i) if (weight(i) == 3) triples.push_back(i);
    assert(triples.size() == 35);
    Mask required = 0, allowed = 0;
    array<Mask,35> meet{};
    for (int j = 0; j < 35; ++j) {
        bool ok = true;
        for (int e : pairs) {
            if ((triples[j]&e) == e) required |= Mask(1)<<j;
            if (!(triples[j]&e)) ok = false;
        }
        if (ok) allowed |= Mask(1)<<j;
        for (int k = 0; k < 35; ++k)
            if (triples[j] & triples[k]) meet[j] |= Mask(1)<<k;
    }
    assert(!(required & ~allowed));

    array<int,7> a;
    iota(a.begin(), a.end(), 0);
    vector<array<int,35>> permutations;
    do {
        auto image = [&](int t) {
            int out = 0;
            for (int i = 0; i < 7; ++i)
                if (t & (1<<i)) out |= 1<<a[i];
            return out;
        };
        vector<int> moved;
        for (int e : pairs) moved.push_back(image(e));
        sort(moved.begin(), moved.end());
        if (pairs != moved) continue;
        array<int,35> p;
        for (int i = 0; i < 35; ++i) {
            p[i] = find(triples.begin(), triples.end(), image(triples[i])) - triples.begin();
            assert(p[i] < 35);
        }
        permutations.push_back(p);
    } while (next_permutation(a.begin(), a.end()));

    unordered_set<Mask> seen;
    size_t total = 0;
    auto visit = [&](auto self, Mask chosen, Mask rest) -> void {
        ++total;
        if (!seen.count(chosen)) {
            array<int,128> green{};
            for (int e : pairs) green[e] = 1;
            for (int j = 0; j < 35; ++j) green[triples[j]] = (chosen>>j)&1;
            for (int i = 0; i < 128; ++i)
                if (weight(i) > 3) green[i] = !green[127-i];
            check_game(green);
            for (const auto& p : permutations) {
                Mask moved = 0;
                for (Mask x = chosen; x; x &= x-1)
                    moved |= Mask(1) << p[__builtin_ctzll(x)];
                seen.insert(moved);
            }
        }
        while (rest) {
            int j = __builtin_ctzll(rest);
            rest &= rest-1;
            self(self, chosen | (Mask(1)<<j), rest & meet[j]);
        }
    };
    visit(visit, required, allowed & ~required);
    assert(seen.size() == total);
    cout << total << ' ';
}
} // namespace

int main() {
    cout << "pairs labeled representatives nodes largest" << endl;
    for (int e = -2; e <= 6; ++e) {
        games = nodes = largest = 0;
        if (e == -2) {
            cout << "singleton 1 ";
            array<int,128> green{};
            for (int i = 0; i < 128; ++i) green[i] = i&1;
            check_game(green);
        } else if (e == -1) {
            cout << "triangle ";
            enumerate({3,5,6});
        } else {
            cout << e << ' ' << flush;
            vector<int> pairs;
            for (int j = 1; j <= e; ++j) pairs.push_back(1+(1<<j));
            enumerate(pairs);
        }
        cout << games << ' ' << nodes << ' ' << largest << endl;
    }
}
