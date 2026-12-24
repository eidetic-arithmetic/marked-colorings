// Returning the ordinary centers when one mark remains on nine points.
// See returning-centers.md.
#define SMALL_MARKED_ORDER 9
#include "eleven_demand.hpp"
#include "two_colors.hpp"

using Cells = vector<vector<int>>;
vector<Type> types;
vector<int> triples;
Family outside[512];
int cases[9]{}, most[9]{}, pairs_checked;
TwoColors<124> solver;
int assignments;

void last(const Family &first, const Family &second, const Row &d, int need) {
    ++pairs_checked;
    int cost = int(d[0].count())-need;
    if (!one_color(d[0], cost)) return;
    // 'need' is computed allowing 34 losses. With q exceptions on the
    // core we need 8-q more payments.
    Family either = first | second, both = first & second;
    int shortfall[512]{};
    for (int t : triples)
        shortfall[t] = 1+(t & 1)-(first & outside[t]).none()-(second & outside[t]).none();
    for (int q = 4; q <= 8; ++q) {
        if (!one_color(d[0], cost-8+q)) continue;
        ++cases[q];
        assert(q > 4);
        int good = 0;
        for (int i = 0; i < V; ++i) {
            int b = points[i];
            int lost = (b & 1) ? both[i] : either[i];
            Family eligible = d[0];
            if (!(b & 1) || either[i]) eligible.reset(i);
            for (int t : triples) if (!(b & t)) {
                if (shortfall[t] > 1) {
                    eligible.reset();
                    break;
                }
                if (shortfall[t] == 1) eligible &= ~outside[t];
            }
            if (one_color(eligible, int(eligible.count())-need-8+q-lost)) ++good;
        }
        most[q] = max(most[q], good);
        assert(good < 2*q-8);
    }
}

void regular() {
    Row d;
    d[0].set();
    d[1] = star[0];
    Cells initial{{0}, {1,2,3,4,5,6,7,8}};
    for (const auto &a : types) if (a.size >= 50) {
        auto first = [&](const Family &f) {
            Row r = pay(d, f);
            Cells groups{{0}};
            for (int i = 1; i < N; ++i) {
                auto same = [&](const vector<int> &g) {
                    for (auto v = f._Find_first(); v < V; v = f._Find_next(v))
                        if (!f[interchange[g.front()][i][v]]) return false;
                    return true;
                };
                auto it = find_if(groups.begin()+1, groups.end(), same);
                if (it == groups.end()) groups.push_back({i});
                else it->push_back(i);
            }
            int quota = (148-a.size+1)/2;
            assert(quota >= 49);
            for (const auto &b : types) if (b.size >= quota && b.size <= a.size) {
                auto second = [&](const Family &g) {
                    if (a.size == b.size && (g & ~star[0]).count() > (f & ~star[0]).count())
                        return;
                    int need = 148-a.size-int((g & r[0]).count());
                    last(f, g, pay(r, g), need);
                };
                Place<decltype(second)> p{groups, b, r[0], r[0], second};
                p.run(0, 0, b.size-quota, b.size-quota, {});
            }
        };
        Place<decltype(first)> p{initial, a, d[0], d[0], first};
        p.run(0, 0, 0, 0, {});
    }
    cout << pairs_checked << " regular pairs" << endl;
    for (int q = 4; q <= 8; ++q)
        cout << q << " exceptions: " << cases[q] << " pairs, at most " << most[q]
             << " fully supplied exceptions" << endl;
}

constexpr int A = 30; // the marked Hilton--Milner exception
int residual(int t) { return 1+(t & 1)-((t & 1) && (t & A)); }

void marked_case(int b, int exempt) {
    using Set = bitset<124>;
    int n = 0, s[124];
    for (int v : points) {
        if ((v & (A | 1)) == v) continue;  // four losses at neighbors, exception paid
        int need = residual(v) - (v == b);
        for (int i = 0; i < need; ++i) {
            assert(n < 124);
            s[n] = v;
            solver.adj[n].reset();
            for (int j = 0; j < n; ++j)
                if (v == s[j] || !(v & s[j])) solver.adj[n].set(j), solver.adj[j].set(n);
            ++n;
        }
    }
    assert(n == 124);
    vector<Set> free_choice;
    Set excluded;
    for (int t : triples) if (!(t & b) && t != exempt) {
        Set x;
        for (int i = 0; i < n; ++i) if (!(t & s[i])) x.set(i);
        if (residual(t) == 2) excluded |= x;
        else free_choice.push_back(x);
    }
    int k = free_choice.size();
    for (int mask = 0; mask < (1 << max(0, k-1)); ++mask) {
        ++assignments;
        Set no[2] = {excluded, excluded};
        for (int i = 0; i < k; ++i) no[mask >> i & 1] |= free_choice[i];
        int budget = (exempt ? 25 : 29) - int((no[0] & no[1]).count());
        if (budget >= 0)
            assert(!solver.possible(no[1] & ~no[0], no[0] & ~no[1], ~(no[0] | no[1]), budget));
    }
}

void marked_center() {
    bool seen[2][5]{};
    for (int b : points) {
        int x = b & 1, h = __builtin_popcount(b & A);
        if (seen[x][h] || b == A || (x && (h == 1 || h == 3))) continue;
        seen[x][h] = true;
        marked_case(b, 0);
        for (int t : triples) if (!(t & b)) marked_case(b, t);
    }
    cout << assignments << " assignments with a marked center, " << solver.calls
         << " nodes" << endl;
}

int main(int argc, char **argv) {
    assert(argc == 2);
    prepare();
    for (int t = 0; t < (1 << N); ++t) if (__builtin_popcount(t) == 3) {
        triples.push_back(t);
        for (int i = 0; i < V; ++i) if (!(points[i] & t)) outside[t].set(i);
    }
    int tau, size;
    ifstream in(argv[1]);
    while (in >> tau >> size) types.emplace_back(tau, size, in);
    assert(in.eof() && types.size() == 11);
    marked_center();
    regular();
}
