// Nick Etz and Jason Gray, with OpenAI assistance.
// Equality on three layers. See Pair-Inverse.md.
#include "shift_graph.hpp"
#include <iostream>
using namespace std;

using Graph = shift_graph::Checker<1344>;
using Set = Graph::Set;
Graph graph;
int main() {
    vector<int> sites;
    for (int x = 0; x < 3072; ++x)
        if (shift_graph::weight(x) == 5) sites.push_back(x);
    const int n = sites.size();
    assert(n == 672);
    vector<vector<int>> parts = {{},{1024},{2048}};
    for (int i = 0; i < 10; ++i) parts[0].push_back(1<<i);
    assert(graph.possible(sites,parts,0));  // initialize the graph

    Set active;
    vector<int> forbidden[2];
    for (int i = 0; i < 2*n; ++i)
        if (!graph.conflict[i][i]) active.set(i);

    for (int r : {0,1}) {
        // Color r uses a majority on its first three ordinary points.
        // The other color uses its own first ordinary point.
        const int T = r ? 896 : 7, x = r ? 1 : 512;
        Set bad;
        for (int i = 0; i < 2*n; ++i) {
            int site = sites[i%n];
            if (!active[i] || site < 1024) continue;
            int k = shift_graph::weight(site & T);
            bool good = i/n == r ? k >= 2 : (site & x) && k <= 1;
            if (!good) bad.set(i);
        }
        for (int i = 0; i < 2*n; ++i)
            if (bad[i] && (bad & graph.downset[i]).count() == 1)
                forbidden[r].push_back(i);
        assert(forbidden[r].size() == 6);
    }
    long long before = graph.nodes;
    int tests = 0;
    for (int i : forbidden[0]) for (int j : forbidden[1]) {
        Set descendants = graph.downset[i] | graph.downset[j];
        assert((descendants & ~active).none());
        int count = 0;
        for (int t = 0; t < n; ++t)
            count += descendants[t] || descendants[t+n];
        Set remaining = active & ~graph.drop[i] & ~graph.drop[j];
        Graph::Matching mat;
        mat.fill(-1);
        assert(!graph.possible(remaining,477-count,mat));
        ++tests;
    }
    cout << "pairs " << tests << ", nodes " << graph.nodes-before << endl;
}
