// Graph placements at fourteen and the disjoint triple test.
#include "unmarked_graph.hpp"
#include <map>

struct Check : Unmarked<14> {
    map<string, int> frequencies;

    int packing(const Family &r) {
        vector<int> w;
        for (int i = 0; i < sites; ++i) if (r[i]) w.push_back(points[i]);
        // A fixed ordering spreads the high bits of the masks.
        auto key = [](int x) { return uint32_t(x)*2654435761u; };
        sort(w.begin(), w.end(), [&](int a, int b) { return key(a) < key(b); });
        int packed = 0;
        for (size_t i = 0; i < w.size(); ++i) if (w[i]) {
            bool done = false;
            for (size_t j = i+1; !done && j < w.size(); ++j) if (w[j] && !(w[j] & w[i])) {
                for (size_t k = j+1; k < w.size(); ++k)
                    if (w[k] && !(w[k] & (w[i] | w[j]))) {
                        ++packed;
                        w[j] = w[k] = 0;
                        done = true;
                        break;
                    }
            }
        }
        return packed;
    }

    void check(const Family &r) {
        ++frequencies[row];
        assert(amount[0] == 2);
        if (row == "55551") {
            int used = 0;
            for (size_t i = 0; i < row.size(); ++i)
                used |= chosen[i]->center | chosen[i]->leaves;
            assert(used == full);  // four disjoint triples and the complementary pair
            return;
        }
        int allowance = limit - 2*(13*14-69);
        assert(packing(r) > allowance);
    }
};

int main(int argc, char **argv) {
    assert(argc == 2);
    ifstream in(argv[1]);
    Check c;
    int best, limit, rows = 0;
    string s;
    while (in >> s >> best >> limit) {
        ++rows;
        c.run(s, best, limit, [&](const auto &, const auto &r) { c.check(r); });
    }
    assert(in.eof() && rows == 66 && c.survivors == 32);
    cout << c.calls << " prefixes, " << c.survivors << " final tests" << endl;
    for (auto [t, n] : c.frequencies) cout << t << " " << n << endl;
}
