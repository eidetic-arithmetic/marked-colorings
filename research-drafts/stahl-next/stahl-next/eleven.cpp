// Four colors and the large-mass reduction in eleven.md and high-eleven.md.
#include "eleven_types.hpp"
#include "two_colors.hpp"

struct Check {
    enum Task { unmarked, two_exceptions, projection };
    Task task;
    int maximum = 0;
    explicit Check(Task which) : task(which) {}
    int pairs = 0, triple = 0, skipped = 0;
    TwoColors<192> solver;
    int image[N]{}, used[N]{};

    void finish(const Family &residual) {
        if (task == projection) {
            for (const auto &ground : nine)
                maximum = max(maximum, int((~residual & ground).count()));
            return;
        }
        const int budget = (task == unmarked ? 26 : 29);
        for (const auto &ground : nine) if (int((residual & ground).count()) > 96 + budget) {
            ++skipped;  // two colors can cover only 96 of these
            return;
        }
        int n = 0, member[192];
        assert(residual.count() <= 192);
        for (auto i = residual._Find_first(); i < V; i = residual._Find_next(i))
            member[n++] = points[i];
        bitset<192> all;
        for (int i = 0; i < n; ++i) {
            all.set(i);
            solver.adj[i].reset();
            for (int j = 0; j < n; ++j)
                if (!(member[i] & member[j])) solver.adj[i].set(j);
        }
        assert(!solver.possible({}, {}, all, budget));
    }

    // Place the second family on the labels of the first. Within each
    // source cell, target cells are visited in nondecreasing order.
    void place(const Type &a, const Type &b, int i, int from, int budget, Family covered) {
        if (i == N) {
            ++pairs;
            if (b.tau == 3) ++triple;
            finish(~covered);
            return;
        }
        for (int j = b.same[i] ? from : 0; j < int(a.cells.size()); ++j) {
            const auto &cell = a.cells[j];
            if (used[j] == int(cell.size())) continue;
            int bit = image[i] = 1 << cell[used[j]];
            int left = budget;
            Family add;
            for (auto [l, m, r] : b.completed[i]) {
                int k = index_of[bit | image[l] | image[m] | image[r]];
                if (a.family[k] && --left < 0) break;
                add.set(k);
            }
            if (left < 0) continue;
            ++used[j];
            place(a, b, i + 1, j, left, covered | add);
            --used[j];
        }
    }
};

int main(int argc, char **argv) {
    assert(argc == 2);
    setup();
    const auto types = read_types(argv[1]);
    Check check(Check::unmarked);
    for (const auto &a : types) if (a.size >= 76) {
        int need = (304 - a.size + 2) / 3;
        assert(need >= 68);
        for (const auto &b : types) if (need <= b.size && b.size <= a.size)
            check.place(a, b, 0, 0, b.size - need, a.family);
    }
    cout << check.pairs << " placements, " << check.triple << " with second covering number 3, "
         << check.skipped << " excluded on nine points\n"
         << check.pairs - check.skipped << " residual graphs, "
         << check.solver.calls << " search nodes, none feasible\n";
    assert(check.pairs == 50261 && check.triple == 44 && check.skipped == 818);

    const auto &hm = types[0];
    assert(any_of(star, star + N, [&](Family f) { return (hm.family & ~f).count() == 1; }));

    Check pair(Check::two_exceptions);
    // Two different centers give at most 36 common star members
    // and at most two common members outside those.
    pair.place(hm, hm, 0, 0, 38, hm.family);
    cout << pair.pairs << " pairs of one-exception classes, "
         << pair.skipped << " excluded on nine points, "
         << pair.solver.calls << " nodes, none feasible at 29\n";

    Check proj(Check::projection);
    for (const auto &a : types) for (const auto &b : types)
        if (a.size <= 92 && b.size <= a.size && a.size + b.size >= 178)
            proj.place(a, b, 0, 0, b.size, a.family);
    cout << proj.pairs << " pairs for projection, maximum union "
         << proj.maximum << " on nine points\n";
    assert(proj.maximum == 93);
}
