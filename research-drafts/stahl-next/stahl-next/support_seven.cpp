// Nick Etz and Jason Gray, with OpenAI assistance.
// g++ -std=c++17 -O3 -march=native support_seven.cpp -o /tmp/support_seven
// Run with assertions enabled. See Seven-Point-Traces.md.
#include "shift_graph.hpp"
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_set>
using namespace std;

namespace {
using Mask = uint64_t;
using shift_graph::weight;
shift_graph::Checker<2 * 792> graph;
long long largest;
int games;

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
    long long start = graph.nodes;
    assert(!graph.possible(Q, parts, int(Q.size())-89));
    largest = max(largest, graph.nodes-start);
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
        games = graph.nodes = largest = 0;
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
        cout << games << ' ' << graph.nodes << ' ' << largest << endl;
    }
}
