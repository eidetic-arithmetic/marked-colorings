// Regular completions at the last two retained orders.
// Compile with -DRETAINED_ORDER=12 or 13 and run with list, mass, center flag.
// Append "direct" to test budget 29 without using a smaller ground.
#include "retained_prices.hpp"
#include "retained_tail.hpp"
#include <string>

struct Search {
    const vector<Generated> &types;
    int mass_flag, hm, colors, loss, four_from;
    Family forbidden, witness, ordinary, prior[8];
    int gain[8]{}, secondary[8]{}, ordinal[8]{};
    uint64_t nodes[8]{}, cuts[8]{};
    GroupPrices prices;
    Packing pack;
    Tail tail;

    Search(const vector<Generated> &t, int w, int j, bool direct)
        : types(t), mass_flag(w), hm(j), colors(N-7+w-j), loss(29-4*j), four_from(N) {
        if (!direct && w && !j) {
            if (N == 12) loss = 32;
            else four_from = 1;  // use the 12-point bound away from the mark
        }
        ordinary.set();
        if (w) ordinary &= ~star[0];
        if (j) for (int i = 0; i < V; ++i) {
            if ((points[i] & 31) == points[i]) forbidden.set(i);
            if (!(points[i] & 31)) witness.set(i);
        }
    }

    void report(int first) const {
        cout << "First types " << first << ", prefixes";
        for (int i = colors-1; i >= 2; --i) cout << " " << nodes[i];
        cout << ", price cuts";
        for (int i = colors-2; i >= 2; --i) cout << " " << cuts[i];
        cout << ", packed " << pack.quick << " " << pack.longer
             << ", graphs " << tail.graphs << " survivors " << tail.survivors << endl;
    }

    void search(int left, int need, const Row &r, const Cells &groups) {
        ++nodes[left];
        if (left == 2 && pack.rejects(r[0],r[1],loss)) return;
        if (left <= colors-2 &&
            !prices.possible(r,left,need,gain[colors],gain[left+1],prior[left+1],forbidden,four_from)) {
            ++cuts[left];
            return;
        }
        if (left == 2) {
            assert(!tail.passes(r,loss,gain[3]));
            return;
        }

        int quota = (need+left-1)/left;
        assert(quota >= catalog_cut);
        prior[left] = r[0];
        Degrees available;
        available.measure(r[0]);
        int cap = left == colors ? regular_size : gain[colors];

        auto visit = [&](const Family &f) {
            if (hm && (f & witness).none()) return;
            for (int i = left+1; i <= colors; ++i) {
                Family old = f & prior[i];
                int score = old.count();
                if (score > gain[i]) return;
                if (score == gain[i] && (ordinal[left] < ordinal[i] ||
                    (ordinal[left] == ordinal[i] && int((old & ordinary).count()) > secondary[i])))
                    return;
            }
            Family paid = f & r[0];
            gain[left] = paid.count();
            secondary[left] = (paid & ordinary).count();
            assert(gain[left] >= quota);
            int target = need-gain[left];
            if (left == 3) search(2,target,pay(r,f),{});
            else search(left-1,target,pay(r,f),refine(groups,f));
        };

        for (int i = 0; i < int(types.size()); ++i) {
            const auto &t = types[i];
            if (t.type.size < quota) break;
            if (t.type.size > cap) continue;
            // All allowed completions have full gain at the first step.
            if (left < colors && t.type.size == cap && i < ordinal[colors]) continue;
            ordinal[left] = i;
            Generate<decltype(visit)> p{t, groups, available, r[0], forbidden,
                                        t.type.size-quota, visit, four_from};
            p.place(0,0,{});
            if (left == colors) report(i+1);
        }
    }

    void run() {
        Row r;
        r[0] = ~forbidden;
        if (hm) r[1] = star[0] & ~(star[1] | star[2] | star[3] | star[4]);
        else if (mass_flag) r[1] = star[0];
        Cells cells;
        if (mass_flag) cells.push_back({0});
        if (hm) cells.push_back({1,2,3,4});
        cells.push_back({});
        for (int i = hm ? 5 : mass_flag; i < N; ++i) cells.back().push_back(i);
        int target = mass(r)-loss;
        cout << N << " points, mark " << mass_flag << ", marked center " << hm
             << ", regular colors " << colors << ", need " << target << endl;
        if (four_from < N) cout << "Four exceptions from point " << four_from << endl;
        search(colors,target,r,cells);
        assert(nodes[2] == pack.quick + pack.longer + cuts[2] + tail.graphs);
        cout << "Two-color nodes " << tail.calls << ", pool nodes " << tail.visits
             << ", no solution" << endl;
    }
};

int main(int argc, char **argv) {
    assert(argc == 4 || (argc == 5 && string(argv[4]) == "direct"));
    auto flag = [](string s) {
        assert(s == "0" || s == "1");
        return int(s == "1");
    };
    int w = flag(argv[2]), j = flag(argv[3]);
    assert(j <= w);
    prepare();
    const auto catalog = read_types(argv[1],catalog_cut);
    const auto types = make_shapes(catalog);
    Search search(types,w,j,argc == 5);
    search.run();
}
