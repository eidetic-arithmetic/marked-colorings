// A price table with all seven variables retained. See Opposite-Fives.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>

using namespace std;
using Price = long long;
using Row = array<Price, 16>;
using Pattern = array<unsigned char, 7>;
constexpr Price unit = 1000000, infinity = 1LL << 55;

int first(int s) { return s/4; }
int second(int s) { return s%4; }
bool equal_color(int a, int b) { return a && a == b; }
bool incompatible(int a, int b) {
    return equal_color(first(a), second(b)) || equal_color(second(a), first(b));
}
bool uses(int state, int c) {
    return equal_color(first(state), c) || equal_color(second(state), c);
}

// Four kinds (centers, complementary pair, left extensions, right
// extensions), each with two yes/no questions about distinguished points.
struct Variable {
    vector<int> domain;
    int copies;
    Row price{};
};

array<Variable, 16> variables;

void initialize() {
    for (int index = 0; index < 16; ++index) {
        Variable &v = variables[index];
        int kind = index/4, a = index/2%2, b = index%2;
        v.copies = (a ? 4 : 6) * (kind < 2 ? (b ? 4 : 6) : (b ? 1 : 4));
        for (int state = 0; state < 16; ++state) {
            int x = first(state), y = second(state);
            if (kind == 0) {
                if ((a && y == 1) || (b && y == 2)) continue;
            } else if (kind == 1) {
                if ((b && x > 1) || (a && y && y != 2) || equal_color(x, y)) continue;
            } else {
                int c = kind == 2 ? 1 : 2;
                if (x == 3 || y == 3-c || (a && x != c) ||
                    (b && x == 3-c && y == 3)) continue;
            }
            v.domain.push_back(state);
            v.price[state] = unit*((!x) + (!y));
        }
    }
}

struct Factor {
    int copies;
    array<int, 7> type;
    array<Row, 7> message{};
    vector<Pattern> legal;

    void enumerate(Pattern &p, int k) {
        if (k == 7) {
            legal.push_back(p);
            return;
        }
        for (int i : variables[type[k]].domain) {
            if (k == 1 && incompatible(i, p[0])) continue;
            if (k == 2 && (uses(p[0], first(i)) || uses(p[1], second(i)))) continue;
            if ((k == 3 || k == 4) &&
                (incompatible(i, p[0]) || uses(i, second(p[2])))) continue;
            if (k >= 5 && (incompatible(i, p[1]) || uses(i, first(p[2])) ||
                           incompatible(i, p[3]) || incompatible(i, p[4]))) continue;
            p[k] = i;
            enumerate(p, k+1);
        }
    }

    Price minima(array<Row, 7> &marginal) const {
        for (auto &row : marginal) row.fill(infinity);
        Price low = infinity;
        for (const auto &p : legal) {
            Price val = 0;
            for (int k = 0; k < 7; ++k) val += message[k][p[k]];
            for (int k = 0; k < 7; ++k)
                marginal[k][p[k]] = min(marginal[k][p[k]], val);
            low = min(low, val);
        }
        return low;
    }

    void step() {
        array<Row, 7> marginal;
        minima(marginal);
        for (int k = 0; k < 7; ++k) {
            Variable &v = variables[type[k]];
            assert(copies % v.copies == 0);
            int d = copies/v.copies;
            for (int i : v.domain) {
                Price low = marginal[k][i];
                assert(low > -infinity && low < infinity);
                Price delta = (v.price[i] - 18*low)/(3*(d+18));
                message[k][i] += delta;
                v.price[i] -= d*delta;
                assert(abs(message[k][i]) < (1LL << 32));
                assert(abs(v.price[i]) < (1LL << 32));
            }
        }
    }
};

int main() {
    initialize();
    vector<Factor> factors;
    for (int g = 0; g < 3; ++g) for (int t = 0; t < 3; ++t) {
        int a = g == 1, c = g == 2, b = t == 1, d = t == 2;
        Factor f{};
        f.copies = (g ? 12 : 6)*(t ? 12 : 6)*4;
        f.type = {2*a+b, 2*c+d, 4+2*a+d, 8+2*a+d, 8+2*a, 12+2*d+a, 12+2*d};
        Pattern p{};
        f.enumerate(p, 0);
        cout << g << ' ' << t << ' ' << f.legal.size() << '\n';
        factors.push_back(move(f));
    }
    for (int iter = 0; iter < 101; ++iter)
        for (auto &f : factors) f.step();

    Price sum = 0;
    for (auto &f : factors) {
        array<Row, 7> bins;
        sum += f.copies * f.minima(bins);
    }
    for (auto &v : variables) {
        Price low = infinity;
        for (int i : v.domain) low = min(low, v.price[i]);
        sum += v.copies * low;
    }
    cout << "remaining price " << sum << " / " << unit << '\n';
    assert(sum > 39*unit);
}
