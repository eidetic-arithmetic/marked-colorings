// Four regular restrictions on eleven points. See return-eleven.md.
#include "regular.hpp"
#include "two_colors.hpp"

struct Triple {
    int mask;
    Family extend, outside;
};
vector<Triple> triples;

struct Residual : TwoColors<192> {
    int site[192];
    Family first, second;
    int pairs = 0, passed = 0;
    uint64_t visits = 0;

    // The last two actual classes are contained in p and q. A set in
    // dropped is outside the first two completions and neither of the
    // last two actual classes uses it.
    bool enough_centers(const Family &dropped, const Family &p, const Family &q) {
        Family holes = dropped | ~(first | second | p | q);
        int h = holes.count();
        if (h > 29) return false;
        if (h <= 26) return true;
        Family only_a = first & ~(second | p | q);
        Family only_b = second & ~(first | p | q);
        vector<int> bad;
        for (const auto &t : triples) {
            if ((t.extend & ~p).none() || (t.extend & ~q).none()) continue;
            if (int((t.outside & only_a).count()) <= 29-h) continue;
            if (int((t.outside & only_b).count()) <= 29-h) continue;
            bad.push_back(t.mask);
        }
        // A site assigned to an internal exception uses one center
        // plus at least one more for each unsupplied triple outside it.
        int least[3] = {7, 7, 7};
        for (auto i = holes._Find_first(); i < V; i = holes._Find_next(i)) {
            int cost = 1;
            for (int t : bad) cost += !(t & points[i]);
            for (int &a : least) if (cost < a) swap(cost, a);
        }
        int total = 0;
        for (int i = 0; i < h-26; ++i) total += least[i];
        return total <= 6;
    }

    // Branch on a payment from an actual class, or no payment.
    // Preserve the pools of sites compatible with the assignments,
    // including sites already covered by the first two completions.
    bool search(Set x, Set y, Set z, int k, Family p, Family q, Family dropped) {
        ++visits;
        if (k < 0 || over_budget(x, y, z, k)) return false;
        if (!enough_centers(dropped, p, q)) return false;
        int v = -1, best = -1, side = 0;
        auto scan = [&](const Set &s, int label) {
            for (auto i = s._Find_first(); i < 192; i = s._Find_next(i)) {
                int score = 20 * (s & adj[i]).count() + (z & adj[i]).count();
                if (score > best) best = score, v = i, side = label;
            }
        };
        scan(x, 1);
        scan(y, 2);
        if (!side) {
            for (auto i = z._Find_first(); i < 192; i = z._Find_next(i)) {
                int degree = (z & adj[i]).count();
                if (degree > best) best = degree, v = i;
            }
            if (v < 0) return true;
            z.reset(v);
            const Family &out = disjoint[site[v]];
            if (search({}, adj[v] & z, z & ~adj[v], k, p & ~out, q, dropped)) return true;
            if (search(adj[v] & z, {}, z & ~adj[v], k, p, q & ~out, dropped)) return true;
            return search({}, {}, z, k-1, p, q, dropped.set(site[v]));
        }
        if (side == 2) swap(x, y), swap(p, q);
        x.reset(v);
        Set forced = x & adj[v];
        int cost = forced.count();
        if (cost <= k) {
            Family lost = dropped;
            for (auto i = forced._Find_first(); i < 192; i = forced._Find_next(i))
                lost.set(site[i]);
            if (search(x & ~adj[v], y | (z & adj[v]), z & ~adj[v], k-cost,
                       p & ~disjoint[site[v]], q, lost)) return true;
        }
        return search(x, y, z, k-1, p, q, dropped.set(site[v]));
    }

    void check(const Family &a, const Family &b) {
        ++pairs;
        Family r = ~(a | b);
        for (const Family &u : nine) if ((u & r).count() > 96+29) return;
        Set all;
        int n = 0;
        for (auto i = r._Find_first(); i < V; i = r._Find_next(i)) {
            assert(n < 192);
            all.set(n);
            site[n] = i;
            adj[n].reset();
            for (int j = 0; j < n; ++j) if (disjoint[i][site[j]]) {
                adj[n].set(j);
                adj[j].set(n);
            }
            ++n;
        }
        if (!possible({}, {}, all, 29)) return;
        ++passed;
        first = a;
        second = b;
        Family whole;
        whole.set();
        assert(!search({}, {}, all, 29, whole, whole, {}));
        cout << "Survivor " << passed << ", support " << n << ", nodes " << visits << endl;
    }
};

void unmarked(const vector<Type> &types) {
    for (int t = 0; t < (1 << N); ++t) if (__builtin_popcount(t) == 3) {
        Triple a{t, {}, {}};
        for (int i = 0; i < V; ++i) {
            if ((points[i] & t) == t) a.extend.set(i);
            if (!(points[i] & t)) a.outside.set(i);
        }
        triples.push_back(a);
    }
    Residual solver;
    for (const Type &a : types) if (76 <= a.size && a.size <= 92) {
        int quota = (301-a.size+2)/3;
        assert(quota >= 70);
        Family fresh = ~a.family;
        for (const Type &b : types) if (quota <= b.size && b.size <= a.size) {
            auto visit = [&](const Family &f) { solver.check(a.family, f); };
            Place<decltype(visit)> p{a.cells, b, fresh, fresh, visit};
            p.run(0, 0, b.size-quota, b.size-quota, {});
        }
    }
    assert(solver.pairs == 113010 && solver.passed == 6);
    cout << solver.pairs << " pairs, " << solver.calls << " two-color nodes, "
         << solver.visits << " nodes after returning centers" << endl;
}

int main(int argc, char **argv) {
    assert(argc == 2);
    prepare();
    const auto types = read_types(argv[1]);
    unmarked(types);
}
