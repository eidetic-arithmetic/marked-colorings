// The residual search and the one-exception prices in signed-eleven.md.
#include "eleven_demand.hpp"

// Place one family, in cell order. The two quotas are on two
// supports, which need not exhaust the vertex set.
template<class Accept>
struct Place {
    const vector<vector<int>> &cells;
    const Type &type;
    const Family &small, &full;
    Accept accept;
    int image[N]{}, used[N]{};

    void run(int i, int from, int a, int b, Family f) {
        if (a < 0 || b < 0) return;
        if (i == N) {
            accept(f);
            return;
        }
        for (int j = type.same[i] ? from : 0; j < int(cells.size()); ++j) {
            if (used[j] == int(cells[j].size())) continue;
            int bit = image[i] = 1 << cells[j][used[j]];
            int l = a, r = b;
            Family add;
            for (auto [x, y, z] : type.completed[i]) {
                int v = index_of[bit | image[x] | image[y] | image[z]];
                if (!small[v] && --l < 0) break;
                if (!full[v] && --r < 0) break;
                add.set(v);
            }
            if (l < 0 || r < 0) continue;
            ++used[j];
            run(i + 1, j, l, r, f | add);
            --used[j];
        }
    }
};

struct Catalog {
    const vector<Type> types;
    // All labelings for short, repeated scans near the end.
    vector<Family> large[93];

    explicit Catalog(const char *path) : types(read_types(path)) {
        vector<vector<int>> cells;
        for (int i = 0; i < N; ++i) cells.push_back({i});
        Family all;
        all.set();
        for (const auto &t : types) if (86 <= t.size && t.size <= 92) {
            auto add = [&](Family f) { large[t.size].push_back(f); };
            Place<decltype(add)> p{cells, t, all, all, add};
            p.run(0, 0, 0, 0, {});
        }
    }
};

struct Search {
    const Catalog &catalog;
    int x[N]{}, initial[V]{};
    int h, colors, limit, slack;
    Family outer;
    Row demand;
    Family choice[6], support[6];
    int gain[6]{};
    uint64_t entered[6]{}, priced = 0;

    Search(const Catalog &catalog, int mass, int removed, initializer_list<int> surplus)
        : catalog(catalog), h(removed), colors(4 + mass - removed), limit(26 + removed),
          slack(92 * colors + 101 * h - 304 - 120 * mass) {
        copy(surplus.begin(), surplus.end(), x);
        outer.set();
        int total = 0;
        for (int i = 0; i < N; ++i) {
            total += x[i];
            if (x[i] > 0) outer &= ~star[i];
        }
        assert(total == 4 - colors && slack >= 0 && 92 - slack >= 68);
        for (int i = 0; i < V; ++i) {
            int d = 1;
            for (int a = 0; a < N; ++a) if (points[i] >> a & 1) d -= x[a];
            initial[i] = d;
            assert(d <= int(demand.size()));
            for (int j = 0; j < d; ++j) demand[j].set(i);
        }
    }

    vector<vector<int>> cells(int m) const {
        vector<vector<int>> result;
        for (int a = 0; a < N; ++a) {
            auto fits = [&](const vector<int> &group) {
                int b = group.front();
                if (x[a] != x[b]) return false;
                for (int t = 0; t < m; ++t) {
                    const auto &f = choice[t];
                    for (auto i = f._Find_first(); i < V; i = f._Find_next(i))
                        if (!f[interchange[a][b][i]]) return false;
                }
                return true;
            };
            auto it = find_if(result.begin(), result.end(), fits);
            if (it == result.end()) result.push_back({a});
            else it->push_back(a);
        }
        return result;
    }

    // Price every live site at one, all others at zero. A class
    // placing an exception on a live site has to miss a live set.
    int certificate() const {
        Family live;
        int r[V];
        for (int i = 0; i < V; ++i) {
            r[i] = initial[i];
            for (int a = 0; a < colors; ++a) r[i] -= choice[a][i];
            if (r[i] >= 0) live.set(i);
        }
        bool changed;
        do {
            changed = false;
            for (auto i = live._Find_first(); i < V; i = live._Find_next(i)) {
                Family available = live & disjoint[i];
                for (int a = 0; a < N; ++a)
                    if (!(points[i] >> a & 1) && (available & star[a]).none()) {
                        live.reset(i);
                        changed = true;
                        break;
                    }
            }
        } while (changed);
        int score = 0;
        for (auto i = live._Find_first(); i < V; i = live._Find_next(i)) score += r[i];
        return score;
    }

    void explore(int m, const Row &d, int left) {
        ++entered[m];
        int k = colors - m;
        int outer_mass = 0;
        for (auto &layer : d) outer_mass += (layer & outer).count();
        int need = (outer_mass - limit + k - 1) / k;
        int full_need = mass(d) - limit - 92 * (k - 1);
        int low = max({92 - left, need, full_need});
        assert(low >= 68);
        support[m] = d[0] & outer;
        auto visit = [&](const Family &f) {
            for (int a = 0; a < m; ++a)
                if (int((f & support[a]).count()) > gain[a]) return;
            choice[m] = f;
            gain[m] = (f & support[m]).count();
            Row e = pay(d, f);
            if (k == 1) {
                assert(mass(e) <= limit);
                ++priced;
                assert(certificate() >= 27);
                return;
            }
            if (k == 2 && !one_color(e[0], limit - mass(e) + int(e[0].count()))) return;
            explore(m + 1, e, left - (92 - int(f.count())));
        };
        if (m >= 2 && low >= 86) {
            for (int s = low; s <= 92; ++s)
                for (const auto &f : catalog.large[s])
                    if (int((f & support[m]).count()) >= need &&
                        int((f & d[0]).count()) >= full_need) visit(f);
            return;
        }
        auto groups = cells(m);
        for (const auto &t : catalog.types) if (low <= t.size && t.size <= 92) {
            Place<decltype(visit)> p{groups, t, support[m], d[0], visit};
            p.run(0, 0, t.size - need, t.size - full_need, {});
        }
    }

    void run() {
        explore(0, demand, slack);
        cout << h << " replaced, nonzero surpluses";
        for (int y : x) if (y) cout << ' ' << y;
        cout << " | nodes";
        for (int t = 0; t < colors; ++t) cout << ' ' << entered[t];
        cout << " | final price tests " << priced << endl;
    }
};

int main(int argc, char **argv) {
    assert(argc == 2);
    prepare();
    Catalog catalog(argv[1]);
    Search(catalog, 3, 3, {}).run();
    Search(catalog, 3, 3, {1,-1}).run();
    Search(catalog, 3, 3, {1,1,-1,-1}).run();
    Search(catalog, 3, 3, {1,1,-2}).run();
    Search(catalog, 3, 4, {1}).run();
    Search(catalog, 3, 4, {1,1,-1}).run();
}
