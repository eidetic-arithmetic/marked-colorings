// Full completions on nine and ten points. See two-loss.md.
#include "regular.hpp"

constexpr int K = 3*(N-3)*(N-4)/2 + N-3;
int marks, j, e[2], k;
Family chosen[5], prior[5], ordinary;
int gain[5], tie_score[5];
vector<Type> types;
vector<Shape> shapes;
long long nodes[5], vc_tests, triples;

int demand(int s) {
    return 1 + (marks == 1 ? 2*(s & 1) : __builtin_popcount(s & 3));
}

void test_triples() {
    assert(N == 9 && j == 1);
    ++triples;
    Family good;
    good.set();
    for (int t = 0; t < (1 << N); ++t) if (__builtin_popcount(t) == 3) {
        int available = (t & 1) && (t & e[0]);
        Family outside;
        for (int v = 0; v < V; ++v) if (!(points[v] & t)) outside.set(v);
        for (int c = 1; c <= k; ++c)
            available += (outside & chosen[c]).count() <= 1;
        if (available < demand(t)) good &= ~outside;
    }
    int capacity = 0;
    for (int v = 0; v < V; ++v) if (good[v]) capacity += demand(points[v]);
    assert(capacity < 5);
}

void search(int left, int need, const Row &r, const Cells &groups) {
    ++nodes[left];
    if (left == 1 && (N == 10 || j == 2)) {
        ++vc_tests;
        assert(!one_color(r[0], int(r[0].count()) - need));
        return;
    }
    int quota = (need+left-1)/left;
    assert(quota >= (N == 9 ? 50 : 63));
    prior[left] = r[0];
    auto visit = [&](const Family &f) {
        for (int i = left+1; i <= k; ++i) {
            int x = (f & prior[i]).count();
            if (x > gain[i] ||
                (x == gain[i] && int((f & prior[i] & ordinary).count()) > tie_score[i])) return;
        }
        chosen[left] = f;
        gain[left] = (f & r[0]).count();
        tie_score[left] = (f & r[0] & ordinary).count();
        assert(gain[left] >= quota);
        if (left == 1) test_triples();
        else search(left-1, need-gain[left], pay(r, f), refine(groups, f));
    };
    place_regular(shapes, quota, K, r[0], groups, visit);
}

void solve(int slack) {
    k = N-5-j;
    assert(0 < j && j <= marks && marks <= 2);
    Cells groups;
    for (int x = 0; x < N; ++x) {
        auto same = [&](const vector<int> &c) {
            if (x < marks || c.front() < marks) return false;
            for (int i = 0; i < j; ++i)
                if (((e[i] >> x) & 1) != ((e[i] >> c.front()) & 1)) return false;
            return true;
        };
        auto it = find_if(groups.begin(), groups.end(), same);
        if (it == groups.end()) groups.push_back({x});
        else it->push_back(x);
    }
    Row r;
    for (int v = 0; v < V; ++v) {
        int s = points[v], d = demand(s);
        for (int i = 0; i < j; ++i)
            if ((s & (e[i] | (1 << i))) == s) d = min(d, demand(e[i]));
        for (int i = 0; i < j; ++i)
            if (s == e[i] || ((s >> i & 1) && (s & e[i]))) --d;
        assert(0 <= d && d <= 3);
        for (int h = 0; h < d; ++h) r[h].set(v);
    }
    ordinary = ~star[0];
    if (marks == 2) ordinary &= ~star[1];
    search(k, k*K-slack, r, groups);
}

int main(int argc, char **argv) {
    assert(argc == 3);
    prepare();
    ifstream catalog(argv[1]), cases(argv[2]);
    int t, n, slack;
    while (catalog >> t >> n) types.emplace_back(t, n, catalog);
    assert(catalog.eof() && !types.empty());
    for (const Type &a : types) shapes.emplace_back(a);
    int count = 0;
    while (cases >> marks >> j >> slack) {
        for (int i = 0; i < j; ++i) cases >> e[i];
        assert(cases);
        if (j == 0) continue;
        solve(slack);
        ++count;
    }
    assert(cases.eof() && count == (N == 9 ? 12 : 13));
    cout << N << " points, " << count << " cases, nodes by remaining length";
    for (int l = 1; l <= N-6; ++l) cout << " " << nodes[l];
    cout << ", last color " << vc_tests << ", triple tests " << triples << endl;
}
