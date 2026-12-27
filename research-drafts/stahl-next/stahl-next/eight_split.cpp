// Nick Etz and Jason Gray, with OpenAI assistance.
// See Eight-Split.md. Requires GCC and assertions enabled.
#include "shift_graph.hpp"
#include <iostream>
using namespace std;
using shift_graph::weight;
using Graph = shift_graph::Checker<1472>;
using Set = Graph::Set;
using Matching = Graph::Matching;

constexpr int core = 255, n = 736, allowance = 104;
Graph graph;
Set rows, level[2][4];
long long visits = 0;
int triples[36], pairs_shadow[36];

int choose(int n, int k) {
    if (n < k) return 0;
    int a = 1;
    for (int i = 1; i <= k; ++i) a = a*(n+1-i)/i;
    return a;
}

int shadow(int size, int from, int to) {
    if (!size) return 0;
    assert(from >= to && to > 0 && size > 0);
    if (from == to) return size;
    int m = from;
    while (choose(m+1,from) <= size) ++m;
    int rem = size-choose(m,from);
    int result = choose(m,to);
    if (!rem) return result;
    if (to == 1) return result+1;
    return result+shadow(rem,from-1,to-1);
}

Set initialize() {
    vector<int> sites;
    for (int x = 0; x < 4096; ++x)
        if (weight(x) == 5 && weight(x & core) <= 4) sites.push_back(x);
    assert(sites.size() == n);
    assert(graph.possible(sites,{{1,2,4,8,16,32,64,128},{256,512,1024,2048}},0));
    Set active;
    for (int i = 0; i < 2*n; ++i) {
        int x = sites[i%n];
        if (weight(x & core) == 4) {
            rows.set(i);
            int j = __builtin_ctz(x>>8);
            level[i/n][i<n ? j : 3-j].set(i);
            // Two such sites of one color must intersect in the core,
            // even when their outside point is the same.
            for (int k = (i/n)*n; k < (i/n+1)*n; ++k) {
                int y = sites[k%n];
                if (weight(y & core) != 4) continue;
                bool conflict = true;
                for (int t = 1; t <= 8; ++t) {
                    int mask = (1<<t)-1;
                    if (i >= n) mask <<= 8-t;
                    if (weight(x & mask)+weight(y & mask) > t) conflict = false;
                }
                if (conflict) {
                    graph.conflict[i].set(k);
                    graph.drop[i].set(k);
                }
            }
        }
        if (!graph.conflict[i][i]) active.set(i);
    }
    for (int i = 0; i <= 35; ++i) {
        triples[i] = shadow(i,4,3);
        pairs_shadow[i] = shadow(i,4,2);
    }
    return active;
}

bool possible_counts(const Set& active, const Set& kept) {
    int x[4], y[4], X[4], Y[4];
    for (int i = 0; i < 4; ++i) {
        x[i] = (kept & level[0][i]).count();
        y[i] = (kept & level[1][i]).count();
        X[i] = ((active | kept) & level[0][i]).count();
        Y[i] = ((active | kept) & level[1][i]).count();
    }
    int losses = 140;
    for (int i = 0; i < 4; ++i) {
        if (x[i]+y[3-i] > 35) return false;
        losses -= min(35,X[i]+Y[3-i]);
    }
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; i+j < 3; ++j) {
            int both = max(0,x[i]+y[j]-35);
            losses += max(triples[both],triples[x[i]]+triples[y[j]]-56);
        }
        losses += max(0,pairs_shadow[x[i]]+pairs_shadow[y[3-i]]-28);
    }
    return losses <= allowance;
}

bool visit(Set active, Set kept, Matching mat) {
    ++visits;
    if (!possible_counts(active,kept)) return false;
    int need = 596-allowance-int(kept.count());
    if ((active & rows).none()) return graph.possible(active,need,mat);
    int count = active.count();
    if (need <= 0) return true;
    if (count < need) return false;

    // Use the matching bound alone. Preserve the actual shifted lists
    // during branching on four-set rows.
    graph.search_matching(active,mat,need);
    Set matched;
    for (int i = active._Find_first(); i < 2*n; i = active._Find_next(i)) {
        int j = mat[i];
        if (j < 0) continue;
        assert(j < 2*n && active[j] && graph.conflict[i][j] && !matched[j]);
        matched.set(j);
    }
    if (2*count-int(matched.count()) < 2*need) return false;

    int pivot = -1;
    long long best = -1000000000;
    Set pool = active & rows;
    for (int i = pool._Find_first(); i < 2*n; i = pool._Find_next(i)) {
        int a = (graph.upset[i] & active).count();
        int b = int((graph.drop[i] & active).count())
              - 2*int((graph.downset[i] & active).count());
        long long score = (a+4LL)*(b+5);
        if (score > best) {
            pivot = i;
            best = score;
        }
    }
    assert(pivot >= 0);
    Set add = active & graph.downset[pivot];
    return visit(active & ~graph.drop[pivot], kept | add, mat) ||
           visit(active & ~graph.upset[pivot], kept, mat);
}

int main() {
    Set active = initialize();
    Matching mat;
    mat.fill(-1);
    assert(!visit(active,{},mat));
    cout << "row nodes " << visits << ", final graph nodes " << graph.nodes-1 << endl;
}
