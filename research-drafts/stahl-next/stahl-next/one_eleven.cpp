// One mark on eleven points. Also tests demand after relaxing a
// partly placed family to a single star. See one-eleven.md.
#include "eleven_demand.hpp"
#include "two_colors.hpp"

struct Degrees {
    int single[N]{}, pair[N][N]{};
    void measure(const Family &f) {
        for (int i = 0; i < N; ++i) {
            Family h = star[i] & f;
            single[i] = h.count();
            for (int j = 0; j < i; ++j)
                pair[i][j] = pair[j][i] = (h & star[j]).count();
        }
    }
};

struct Shape : Degrees {
    const Type &type;
    int block[N]{};
    explicit Shape(const Type &t) : type(t) {
        Family ordered;
        for (int i = 0; i < N; ++i) for (auto [a,b,c] : t.completed[i])
            ordered.set(index_of[(1 << i) | (1 << a) | (1 << b) | (1 << c)]);
        assert(int(ordered.count()) == t.size);
        measure(ordered);
        for (int i = N-1; i >= 0; --i)
            block[i] = 1 + (i+1 < N && t.same[i+1] ? block[i+1] : 0);
    }
};

vector<Shape> shapes;
uint64_t nodes[5]{}, tail_tests, two_tests, nine_tests;
Family choice[5], prior[5];
int gain[5], ordinary[5];

void check_two(const Row &d) {
    ++two_tests;
    TwoColors<192> solver;
    bitset<192> all;
    int site[192], n = 0;
    assert(mass(d) <= 192 && d[2].none());
    for (const auto &layer : d)
        for (auto i = layer._Find_first(); i < V; i = layer._Find_next(i)) {
            site[n] = i;
            all.set(n);
            for (int j = 0; j < n; ++j)
                if (site[j] == int(i) || disjoint[i][site[j]])
                    solver.adj[n].set(j), solver.adj[j].set(n);
            ++n;
        }
    assert(!solver.possible({}, {}, all, 26));
}

// Each exposed class still needs members outside every star, even
// after dropping all its members supplied beyond the original demand.
bool replaceable(int last) {
    Family one, two, three;
    for (int i = 0; i <= last; ++i) {
        three |= two & choice[i];
        two |= one & choice[i];
        one |= choice[i];
    }
    Family essential = ~two | (star[0] & ~three);
    for (int i = 0; i <= last; ++i) {
        Family f = essential & choice[i];
        if (f.none()) return true;
        for (int x = points[f._Find_first()]; x; x &= x - 1)
            if ((f & ~star[__builtin_ctz(x)]).none()) return true;
    }
    return false;
}

// For a fixed star, relaxing a color to this star spends
// at most the number of its members avoiding the chosen points.
// Remember comparisons against the least budget for the last color.
struct Bound {
    int low = 0, high = V;
    bool possible(const Row &d, int exceptions, const Family &stars) {
        if (exceptions < low) return false;
        if (exceptions >= high) return true;
        Family r = (d[0] & ~stars) | d[1];
        int budget = 26 + exceptions - int((d[1] & ~stars).count());
        if (one_color(r, budget)) {
            high = exceptions;
            return true;
        }
        low = exceptions+1;
        return false;
    }
};

struct Search {
    int depth, k, need;
    Row demand;
    Degrees available;
    Bound single[N];
    int image[N]{}, label[N]{}, used[N]{}, length[N]{}, cell[N][N]{}, groups = 0;

    Search(int level, const Row &d) : depth(level), k(5-level),
        need((mass(d)-26+k-1)/k), demand(d) {}

    void make_cells() {
        // Point zero is marked. Test transpositions against the full
        // prefix to preserve earlier gains as well as residual demand.
        for (int a = 0; a < N; ++a) {
            auto fits = [&](int b) {
                if (!b) return false;
                for (int t = 0; t < depth; ++t) {
                    const auto &f = choice[t];
                    for (auto i = f._Find_first(); i < V; i = f._Find_next(i))
                        if (!f[interchange[a][b][i]]) return false;
                }
                return true;
            };
            int g = 0;
            while (g < groups && !fits(cell[g][0])) ++g;
            if (g == groups) ++groups;
            cell[g][length[g]++] = a;
        }
    }

    bool allowed(const Shape &t, int i, int x, int waste) {
        int a = t.single[i]-available.single[x];
        if (a > waste) return false;
        if (k == 2 && i == 0) {
            int outside = t.type.size - t.single[i];
            if (outside < 25 && !single[x].possible(demand, outside, star[x])) return false;
        }
        for (int j = 0; j < i; ++j) {
            int y = label[j];
            int b = t.single[j]-available.single[y];
            int both = t.pair[i][j]-available.pair[x][y];
            if (max(0,both)+max(0,a-both)+max(0,b-both) > waste) return false;
        }
        return true;
    }

    void visit(const Family &f) {
        int score = (f & demand[0]).count();
        assert(score >= need);
        for (int j = 0; j < depth; ++j) {
            int prior_score = (f & prior[j]).count();
            if (prior_score > gain[j]) return;
            if (prior_score == gain[j] &&
                int((f & prior[j] & ~star[0]).count()) > ordinary[j]) return;
        }
        choice[depth] = f;
        gain[depth] = score;
        ordinary[depth] = (f & demand[0] & ~star[0]).count();
        if (replaceable(depth)) return;
        Row d = pay(demand, f);
        if (k == 2) {
            ++tail_tests;
            assert(!one_color(d[0], 26 - int(d[1].count())));
            return;
        }
        if (k == 3) {
            for (const Family &u : nine) if ((d[0] & u).count() >= 123) {
                ++nine_tests;
                return;
            }
        }
        Search child(depth+1,d);
        child.run();
    }

    void place(const Shape &t, int i, int start, int waste, int left, Family f) {
        if (i == N) {
            visit(f);
            return;
        }
        // In a source cell all the remaining points must fit into
        // this or later target cells.
        int last = groups-1, room = 0;
        while (last >= 0 && room + length[last] - used[last] < t.block[i]) {
            room += length[last] - used[last];
            --last;
        }
        for (int g = t.type.same[i] ? start : 0; g <= last; ++g) {
            if (used[g] == length[g]) continue;
            int x = label[i] = cell[g][used[g]];
            if (!allowed(t,i,x,waste)) continue;
            int bit = image[i] = 1 << x;
            Family add;
            int r = left;
            for (auto [a,b,c] : t.type.completed[i]) {
                int v = index_of[bit | image[a] | image[b] | image[c]];
                if (!demand[0][v] && --r < 0) break;
                add.set(v);
            }
            if (r < 0) continue;
            ++used[g];
            place(t,i+1,g,waste,r,f | add);
            --used[g];
        }
    }

    void run() {
        ++nodes[depth];
        if (k == 2 && need < 74) {
            check_two(demand);
            return;
        }
        assert(need >= 74);
        prior[depth] = demand[0];
        make_cells();
        available.measure(demand[0]);
        int cap = depth == 0 ? 101 : gain[0];
        for (const auto &t : shapes) {
            if (t.type.size < need) break;
            if (t.type.size > cap) continue;
            int waste = t.type.size - need;
            place(t,0,0,waste,waste,{});
            if (depth == 0) {
                cout << "First size " << t.type.size << ", prefixes";
                for (int i=1;i<=3;++i) cout << " " << nodes[i];
                cout << ", two-color " << two_tests << ", one-color " << tail_tests << endl;
            }
        }
    }
};

int main(int argc, char **argv) {
    assert(argc == 2);
    prepare();
    const auto types = read_types(argv[1]);
    for (const auto &t : types) if (t.size >= 74) shapes.emplace_back(t);
    Family all;
    all.set();
    Search root(0,{all,star[0],{}});
    root.run();
    assert(nodes[1] == 21 && nodes[2] == 14200 && nodes[3] == 2888856);
    assert(nine_tests == 109098 && two_tests == 10808 && tail_tests == 4173);
    cout << nine_tests << " discarded on nine, no solution with one mark\n";
}
