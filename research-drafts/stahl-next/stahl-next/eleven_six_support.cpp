// Nick Etz and Jason Gray, with OpenAI assistance.
// Three upper levels of two-color coverage on eleven points.
#include "shift_graph.hpp"
#include <iostream>
using namespace std;
using shift_graph::weight;
using Graph = shift_graph::Checker<924>;
using Set = Graph::Set;
Graph graph;

void shifted_pairs() {
    vector<int> sites, order;
    int id[2048]{};
    for (int i = 0; i < 11; ++i) order.push_back(1<<i);
    for (int x = 0; x < 2048; ++x) if (weight(x) == 5) {
        id[x] = sites.size();
        sites.push_back(x);
    }
    assert(sites.size() == 462 && graph.possible(sites,{order},0));
    Set active;
    for (int i = 0; i < 924; ++i)
        if (!graph.conflict[i][i]) active.set(i);
    vector<vector<int>> bad[2];
    for (int color : {0,1}) {
        auto vertex = [&](int x) {
            int y = 0;
            for (int i = 0; i < 11; ++i)
                if (x & (1<<i)) y |= 1<<(color ? 10-i : i);
            return 462*color + id[y];
        };
        bad[color].push_back({vertex(1+2+64+128+256)});
        for (int x = 0; x < 32; ++x) if (weight(x) == 3)
            bad[color].push_back({vertex(x+64+128), vertex((63-x)+64+128)});
        assert(bad[color].size() == 11);
    }
    int tests = 0;
    for (auto red : bad[0]) for (auto blue : bad[1]) {
        Set taken, drop;
        for (auto list : {red,blue}) for (int i : list) {
            taken |= graph.downset[i];
            drop |= graph.drop[i];
        }
        assert((taken & ~active).none());
        int count = 0;
        for (int j = 0; j < 462; ++j) count += taken[j] || taken[j+462];
        Graph::Matching mat;
        mat.fill(-1);
        assert(!graph.possible(active & ~drop,360-count,mat));
        ++tests;
    }
    cout << "shifted exclusions " << tests << ", nodes " << graph.nodes-1 << endl;
}

void triangles() {
    vector<int> pairs;
    for (int x = 0; x < 64; ++x) if (weight(x) == 2) pairs.push_back(x);
    assert(pairs.size() == 15);
    for (int mask = 0; mask < (1<<15); ++mask) {
        int e = weight(mask);
        if (e > 12) continue;
        int count = 0, support = 0;
        for (int j = 0; j < 15; ++j) if (mask & (1<<j)) support |= pairs[j];
        for (int x = 0; x < 64; ++x) if (weight(x) == 3) {
            int inside = 0;
            for (int j = 0; j < 15; ++j)
                if ((mask & (1<<j)) && !(pairs[j] & ~x)) ++inside;
            if (inside == 3) ++count;
        }
        assert(count <= e);
        if (e && count == e) assert(e == 10 && weight(support) == 5);
    }
}

void connected() {
    vector<int> pairs;
    for (int x = 0; x < 32; ++x) if (weight(x) == 2) pairs.push_back(x);
    assert(pairs.size() == 10);
    for (int i = 0; i < 20; ++i) for (int j = 0; j < i; ++j) {
        int active = ((1<<20)-1) ^ (1<<i) ^ (1<<j);
        int reached = active & -active, old = 0;
        while (reached != old) {
            old = reached;
            for (int u = 0; u < 20; ++u) if (reached & (1<<u))
            for (int v = 0; v < 20; ++v)
                if (u/10 != v/10 && !(pairs[u%10] & pairs[v%10]))
                    reached |= active & (1<<v);
        }
        assert(reached == active);
    }
}

int main() {
    shifted_pairs();
    triangles();
    connected();
    cout << "triangle and connectivity checks passed" << endl;
}
