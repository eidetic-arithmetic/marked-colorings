// Compare the two-color search to direct enumeration on all five-vertex
// graphs, all nonempty lists, and all deletion budgets.
#include "two_colors.hpp"
#include <algorithm>
#include <iostream>
#include <vector>

int main() {
    using Solver = TwoColors<5>;
    using Set = Solver::Set;
    std::vector<std::pair<Set, Set>> disjoint;
    for (int i = 0; i < 32; ++i) for (int j = 0; j < 32; ++j)
        if (!(i & j)) disjoint.emplace_back(i, j);
    int cases = 0;
    for (int graph = 0; graph < 1024; ++graph) {
        Solver s;
        int index = 0;
        for (int i = 0; i < 5; ++i) for (int j = 0; j < i; ++j)
            if (graph >> index++ & 1) s.adj[i].set(j), s.adj[j].set(i);
        auto independent = [&](Set r) {
            for (int i = 0; i < 5; ++i) if (r[i] && (s.adj[i] & r).any()) return false;
            return true;
        };
        for (auto [x, y] : disjoint) {
            int loss = 5;
            for (auto [a, b] : disjoint)
                if ((a & y).none() && (b & x).none() && independent(a) && independent(b))
                    loss = std::min(loss, 5 - int((a | b).count()));
            for (int k = 0; k <= 5; ++k)
                assert(s.possible(x, y, ~(x | y), k) == (loss <= k));
            ++cases;
        }
    }
    std::cout << cases << " list and graph instances, six budgets each\n";
}
