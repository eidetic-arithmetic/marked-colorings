// Nick Etz and Jason Gray, with OpenAI assistance.
// The first four possible totals of misses outside a pair.
// See Pair-Near.md.
#include "shift_graph.hpp"
#include <cstdint>
#include <iostream>
using namespace std;

using Graph = shift_graph::Checker<1344>;
using Set = Graph::Set;
using shift_graph::weight;
constexpr int n = 672, T = 7, V = 1023, O = V-T;
constexpr int a = 1024, b = 2048;
Graph graph;
vector<int> sites;
int tests = 0, builds = 0;

Set initialize(vector<int> masks) {
    vector<vector<int>> parts;
    int seen = 0;
    for (int mask : masks) {
        assert(!(seen & mask));
        seen |= mask;
        vector<int> part;
        for (int bit = 1; bit <= b; bit *= 2)
            if (bit & mask) part.push_back(bit);
        if (mask) parts.push_back(part);
    }
    assert(seen == 4095);
    assert(graph.possible(sites,parts,0));
    ++builds;
    Set active;
    for (int i = 0; i < 2*n; ++i)
        if (!graph.conflict[i][i]) active.set(i);
    return active;
}

void exclude(Set active, int target) {
    Graph::Matching mat;
    mat.fill(-1);
    ++tests;
    assert(!graph.possible(active,target,mat));
}

void alternatives() {
    Set active = initialize({V,a,b});
    vector<int> minimal[3];
    for (int k = 0; k < 3; ++k) {
        Set bad;
        for (int i = 0; i < 2*n; ++i) {
            int x = sites[i%n];
            if (!active[i] || x < a) continue;
            // Failure of the two majority alternatives or the star pair.
            if (k == 0 && i < n && weight(x & 7) < 2) bad.set(i);
            if (k == 1 && i >= n && weight(x & 896) < 2) bad.set(i);
            if (k == 2 && !(x & (i < n ? 1 : 512))) bad.set(i);
        }
        for (int i = 0; i < 2*n; ++i)
            if (bad[i] && (bad & graph.downset[i]).count() == 1)
                minimal[k].push_back(i);
        assert(minimal[k].size() == (k == 2 ? 4 : 2));
    }
    for (int i : minimal[0]) for (int j : minimal[1]) for (int k : minimal[2]) {
        Set taken = graph.downset[i] | graph.downset[j] | graph.downset[k];
        assert((taken & ~active).none());
        int count = 0;
        for (int u = 0; u < n; ++u) count += taken[u] || taken[u+n];
        Set remaining = active & ~graph.drop[i] & ~graph.drop[j] & ~graph.drop[k];
        exclude(remaining,474-count);
    }
}

// Impose the majority containment only on the first color's extensions.
Set majority(vector<int> parts) {
    Set S = initialize(parts);
    for (int i = 0; i < n; ++i)
        if (sites[i] >= a && weight(sites[i] & T) < 2) S.reset(i);
    return S;
}

void omission_bound() {
    Set S = majority({3,4,O,a,b});
    vector<int> rows;
    Set block;
    for (int i = 0; i < n; ++i)
        if ((sites[i] & (T+a+b)) == 3+a) {
            assert(S[i]);
            rows.push_back(i);
            block.set(i);
        }
    assert(rows.size() == 21);
    for (int i : rows) for (int j : rows) if (j > i)
    for (int k : rows) if (k > j) for (int l : rows) if (l > k)
    for (int m : rows) if (m > l) {
        Set up = graph.upset[i] | graph.upset[j] | graph.upset[k] |
                 graph.upset[l] | graph.upset[m];
        if ((up & block).count() == 5) exclude(S & ~up,474);
    }
}

void ordinary_tests() {
    // An ordinary first-color member wholly outside T.
    int U = 8+16+32+64+128;
    Set S = majority({T,U,O-U,a+b});
    for (int i = 0; i < n; ++i)
        if (!(sites[i] & U)) S.reset(i);
    exclude(S,474);

    // Two exceptions with different T points and different outside parts.
    // After shifting they contain the first three or four of the last six.
    S = majority({1,2,4,8,O-8,a+b});
    int u = 1+8+16+32+64, v = 2+16+32+64+128;
    for (int i = 0; i < n; ++i)
        if (!(sites[i] & u) || !(sites[i] & v)) S.reset(i);
    exclude(S,474);

    // No ordinary displacement witnesses for t = 4 and y = 8.
    S = majority({3,4,8,O-8,a+b});
    for (int i = 0; i < n; ++i) {
        int x = sites[i];
        if (x < a && (x & 4) && weight(x & 3) == 1 && !(x & 8))
            S.reset(i);
    }
    exclude(S,467);

    // A first-color member containing both a and b with fewer than two T points.
    for (int J : {8+16+32,1+8+16}) {
        S = majority({T & J,T & ~J,O & J,O & ~J,a+b});
        for (int i = 0; i < n; ++i)
            if (sites[i] < a && !(sites[i] & J)) S.reset(i);
        exclude(S,474);
    }
}

using Mask = uint64_t;
void connectivity(int k, int erased) {
    vector<int> rows;
    for (int i = 0; i < (1<<(k+4)); ++i)
        if (weight(i) == k) rows.push_back(i);
    int size = rows.size();
    assert(size == (k == 2 ? 15 : 35));
    Mask all = (Mask(1)<<size)-1;
    vector<Mask> neighbors(size);
    for (int i = 0; i < size; ++i) for (int j = 0; j < size; ++j)
        if (!(rows[i] & rows[j])) neighbors[i] |= Mask(1)<<j;
    vector<Mask> deletions = {0};
    for (int j = 0; j < erased; ++j) {
        vector<Mask> next;
        for (Mask d : deletions)
            for (Mask bit = 1; bit <= all; bit <<= 1)
                if (bit > d) next.push_back(d | bit);
        deletions.swap(next);
    }
    auto adjacent = [&](Mask X) {
        Mask out = 0;
        for (; X; X &= X-1) out |= neighbors[__builtin_ctzll(X)];
        return out;
    };
    for (Mask d : deletions) for (Mask e : deletions) {
        Mask X = all ^ d, Y = all ^ e;
        Mask left = X & -X, right = 0, step = left;
        while (step) {
            Mask add = adjacent(step) & Y & ~right;
            right |= add;
            step = adjacent(add) & X & ~left;
            left |= step;
        }
        assert(left == X && right == Y);
    }
    cout << "rank " << k << ", deletion pairs "
         << deletions.size()*deletions.size() << endl;
}

int main() {
    for (int x = 0; x < a+b; ++x) if (weight(x) == 5) sites.push_back(x);
    assert(sites.size() == n);
    alternatives();
    omission_bound();
    ordinary_tests();
    cout << "exclusions " << tests << ", nodes " << graph.nodes-builds << endl;
    connectivity(2,4);
    connectivity(3,2);
}
