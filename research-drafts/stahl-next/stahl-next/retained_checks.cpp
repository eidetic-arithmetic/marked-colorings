// Regression tests. Compare full placements with generator placements,
// then check that pruning keeps demands with explicit payments.
#include "retained_prices.hpp"
#include "retained_tail.hpp"
#include <random>

mt19937 engine(4927);

Family permute(const Family &f) {
    int label[N];
    iota(label,label+N,0);
    shuffle(label,label+N,engine);
    Family g;
    for (auto i = f._Find_first(); i < V; i = f._Find_next(i)) {
        int s = 0;
        for (int p = points[i]; p; p &= p-1) s |= 1 << label[__builtin_ctz(p)];
        g.set(index_of[s]);
    }
    return g;
}

Family sample(Family f, int denominator) {
    for (auto i = f._Find_first(); i < V; i = f._Find_next(i))
        if (!(engine() % denominator)) f.reset(i);
    return f;
}

bool enough_exceptions(const Family &f, int four_from) {
    for (int x = four_from; x < N; ++x)
        if ((f & ~star[x]).count() < 4) return false;
    return true;
}

void compare(const vector<Generated> &types, int four_from = N) {
    Cells cells{{0}, {1,2,3,4}, {}};
    for (int i = 5; i < N; ++i) cells.back().push_back(i);
    Family all, block;
    all.set();
    for (int i = 0; i < V; ++i) if ((points[i] & 31) == points[i]) block.set(i);
    int total = 0, cases = 0;
    for (auto &t : types) {
        // Try placements across the full support, then a partial support
        // with a cap on the number of unusable members.
        for (int mode : {0,1}) {
            Family support = mode ? sample(all, 5) : all;
            Family forbidden = mode ? block : Family{};
            int slack = mode ? t.type.size/5 : 0;
            vector<Family> reference;
            auto keep = [&](const Family &f) {
                if ((f & forbidden).none() && enough_exceptions(f,four_from))
                    reference.push_back(f);
            };
            Place<decltype(keep)> ref{cells,t.type,support,support,keep};
            ref.run(0,0,slack,slack,{});

            size_t n = 0;
            auto compare_one = [&](const Family &f) {
                assert(n < reference.size() && f == reference[n]);
                ++n;
            };
            Degrees d;
            d.measure(support);
            Generate<decltype(compare_one)> g{t,cells,d,support,forbidden,slack,compare_one,four_from};
            g.place(0,0,{});
            assert(n == reference.size());
            assert(mode || four_from < N || n > 0);
            total += n;
            ++cases;
        }
    }
    cout << N << " points, " << cases << " placement comparisons, "
         << total << " matching families" << endl;
}

void witnesses(const vector<Generated> &types, int four_from = N) {
    GroupPrices prices;
    Packing pack;
    Tail tail;
    Family all;
    all.set();
    int high = 0, pairs = 0;
    for (int t = 0; t < 12000; ++t) {
        int k = 2 + t%3, top = 0, previous = 0;
        Family prior = t%4 < 2 ? all : sample(all, 30);
        Row r{t%4 == 0 ? prior : sample(prior, 30),{},{}};
        if (t%5) r[1] = r[0] & star[0];
        Row after = r;
        for (int i = 0; i < k; ++i) {
            size_t end = t%7 == 0 ? types.size() : 11;
            Family f;
            do {
                f = permute(types[engine()%end].type.family);
            } while (!enough_exceptions(f,four_from));
            top = max(top,int(f.count()));
            previous = max(previous,int((prior & f).count()));
            after = pay(after,f);
        }
        int target = mass(r)-mass(after);
        assert(prices.possible(r,k,target,top,previous,prior,{},four_from));
        if (target > k*GroupPrices::c0) ++high;
        if (k != 2) continue;
        // The units actually covered by these two regular families
        // give a feasible instance with zero remaining budget.
        Family twice = r[1] & ~after[0];
        Family once = (r[0] & ~after[0]) | (r[1] & ~after[1]);
        assert(int(once.count()+twice.count()) == target);
        assert(!pack.rejects(once,twice,0));
        if (pairs < 120) {
            assert(tail.passes({once,twice,{}},0,regular_size));
            ++pairs;
        }
    }
    assert(high > 1000 && pairs == 120);
    cout << "12000 price tests, " << high << " above the no-pair cap, "
         << pairs << " positive two-color tests" << endl;
}

int main(int argc, char **argv) {
    assert(argc == 2);
    prepare();
    const auto catalog = read_types(argv[1],catalog_cut);
    const auto types = make_shapes(catalog);
    compare(types);
    witnesses(types);
    if (N == 13) {
        cout << "Requiring four exceptions from point 1" << endl;
        compare(types,1);
        witnesses(types,1);
    }
}
