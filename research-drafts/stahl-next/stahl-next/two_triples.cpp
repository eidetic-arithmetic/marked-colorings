// The two local tables for Two-Triples.md. GNU C++17, assertions enabled.
#ifdef NDEBUG
#error "Assertions are part of the proof."
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <tuple>
#include <vector>

using namespace std;

constexpr int G = 1, R = 2, B = 4;
using Line = array<int, 3>;
using Grid = array<int, 9>;
using Ends = array<int, 6>;

vector<Line> left_lines, right_lines;
int bits(int x) { return __builtin_popcount(x); }

struct Matrix {
    Grid x;
    Ends line_colors{};
    int losses = 0, price = 0, blue_limit = 0;
    unsigned occupied = 0, forbidden = 0;
};

vector<Matrix> matrices;

// Block at a pair Q disjoint from the ordinary triple of x.
// u[i,j] uses all but i on the left and just j on the right.
// v[i,j] uses just i on the left and all but j on the right.
struct Block {
    Grid u{}, v{};
    Block(const Grid& x, const Ends& ends) {
        for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) {
            int k = 3*i+j;
            u[k] = 7 & ~ends[3+j];
            v[k] = 7 & ~ends[i];
            for (int h = 0; h < 3; ++h) {
                if (h != j) u[k] &= ~x[3*i+h];
                if (h != i) v[k] &= ~x[3*h+j];
            }
        }
    }

    // The six complementary sites with four ordinary points have
    // colors s[i] and t[j]. Remove every color used on a disjoint one.
    int first(int i, int j, const Line& s, const Line& t) const {
        return u[3*i+j] & ~(s[i] | t[(j+1)%3] | t[(j+2)%3]);
    }
    int second(int i, int j, const Line& s, const Line& t) const {
        return v[3*i+j] & ~(t[j] | s[(i+1)%3] | s[(i+2)%3]);
    }

    int minimum() const {
        int best = 24;
        for (const Line& s : left_lines) for (const Line& t : right_lines) {
            int loss = count(s.begin(),s.end(),0) + count(t.begin(),t.end(),0);
            for (int i = 0; i < 3 && loss < best; ++i) {
                int red = 0, green = 0;
                for (int j = 0; j < 3; ++j) {
                    int a = first(i,j,s,t);
                    if (!(a & (G|B))) { ++loss; red |= a; }
                    int b = second(j,i,s,t);
                    if (!(b & (R|B))) { ++loss; green |= b; }
                }
                // At most one red in this row and one green in this column.
                loss -= (red != 0) + (green != 0);
            }
            best = min(best,loss);
        }
        return best;
    }
};

void generate(Grid& x, int k, int green_columns, int red_rows) {
    if (k < 9) {
        for (int color : {0,G,R,B}) {
            int col = color == G ? 1 << (k%3) : 0;
            int row = color == R ? 1 << (k/3) : 0;
            if ((col & green_columns) || (row & red_rows)) continue;
            x[k] = color;
            generate(x,k+1,green_columns|col,red_rows|row);
        }
        return;
    }
    Matrix a{x};
    for (int i = 0; i < 9; ++i) {
        a.occupied |= unsigned(x[i]) << (3*i);
        a.line_colors[i/3] |= x[i];
        a.line_colors[3+i%3] |= x[i];
        a.losses += x[i] == 0;
        for (int j = 0; j < 9; ++j)
            if (i/3 != j/3 && i%3 != j%3)
                a.forbidden |= unsigned(x[i]) << (3*j);
    }
    // Terminals on the opposite triple that cannot be colored.
    for (int i = 0; i < 6; ++i) {
        int palette = i < 3 ? G|B : R|B;
        a.losses += (palette & ~a.line_colors[i]) == 0;
    }
    if (a.losses >= 9) return;
    Block block(x,{});
    a.price = block.minimum();
    for (int c : block.u) a.blue_limit += (c & B) != 0;
    for (int c : block.v) a.blue_limit += (c & B) != 0;
    matrices.push_back(a);
}

// Marked triangles of weight 1 (d=5) or 2 (d=6). Keep all labeled
// matrices, since two marked triangles can use unrelated row orders.
using Template = pair<Grid, Ends>;
set<Template> marked[7];
long long compatible = 0, refined = 0, leaves = 0;

bool table(int d, int a, int b, int cap_a, int cap_b) {
    if (a > b) return table(d,b,a,cap_b,cap_a);
    if (d <= 3) return d <= b + (a >= 2);
    if (d == 4) return a < 2 ? b >= 4 && cap_a <= 3 : b >= 3;
    if (d == 5) return b >= 4 && (a >= 4 || cap_a <= 3);
    return d == 6 && a < 2 && b >= 4 && cap_a <= 3;
}

struct Option { Ends used; int extra, price; };

// If blue is possible at a terminal, drop its restrictions and
// charge no loss there. Otherwise keep the forced color or pay a loss.
vector<Option> options(const Matrix& x, const Matrix& y, int d) {
    Ends used{};
    vector<Option> result;
    auto visit = [&](auto& self, int i, int extra) -> void {
        if (extra >= d) return;
        if (i == 6) {
            result.push_back({used,extra,Block(x.x,used).minimum()});
            return;
        }
        int available = (i < 3 ? G|B : R|B) & ~y.line_colors[i];
        used[i] = 0;
        if (!available || (available & B)) {
            self(self,i+1,extra);
        } else {
            self(self,i+1,extra+1);
            used[i] = available;
            self(self,i+1,extra);
        }
    };
    visit(visit,0,0);
    return result;
}

void check_local() {
    for (auto& a : matrices) for (auto& b : matrices) {
        int d = 9-a.losses-b.losses;
        if (d <= 0 || (a.forbidden & b.occupied)) continue;
        ++compatible;
        bool strong = d == 6 || (d == 5 && min(a.price,b.price) < 2);
        if (!strong && table(d,a.price,b.price,a.blue_limit,b.blue_limit)) continue;
        ++refined;
        auto first = options(a,b,d), second = options(b,a,d);
        for (auto& x : first) for (auto& y : second) {
            int t = d - x.extra - y.extra;
            if (t <= 0) continue;
            ++leaves;
            assert(table(t,x.price,y.price,a.blue_limit,b.blue_limit));
            if (t == 6 || (t == 5 && min(x.price,y.price) < 2)) {
                if (x.price >= 4) marked[t].emplace(a.x,x.used);
                else marked[t].emplace(b.x,y.used);
            }
        }
    }
    cout << matrices.size() << " matrices, " << compatible << " ordered pairs, "
         << refined << " refined, " << leaves << " positive refinements\n";
}

void check_cheap_pairs() {
    // At an edge with fewer than d losses, at most d-1-loss extra
    // blue-only sites may be left empty. Relax the other restrictions.
    set<tuple<int,int,int>> cheap;
    for (int d : {5,6}) for (auto& [x,ends] : marked[d]) {
        Block block(x,ends);
        for (const Line& s : left_lines) for (const Line& t : right_lines) {
            int loss = count(s.begin(),s.end(),0) + count(t.begin(),t.end(),0);
            int u = 0, v = 0;
            for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) {
                int a = block.first(i,j,s,t), b = block.second(i,j,s,t);
                loss += (a == 0) + (b == 0);
                if (a == B) u |= 1 << (3*i+j);
                if (b == B) v |= 1 << (3*i+j);
            }
            if (loss >= d) continue;
            int room = d-1-loss;
            assert(bits(u)+bits(v)-room > 3);
            cheap.emplace(u,v,room);
        }
    }
    for (auto [u,v,r] : cheap) for (auto [x,y,s] : cheap)
        assert(bits(u & y)+bits(v & x) > r+s);
    cout << marked[5].size() << " and " << marked[6].size()
         << " marked templates, " << cheap.size() << " cheap patterns\n";
}

int main() {
    for (int color : {G,R})
        for (int a : {0,color,B}) for (int b : {0,color,B}) for (int c : {0,color,B})
            if ((a == color)+(b == color)+(c == color) <= 1)
                (color == G ? left_lines : right_lines).push_back({a,b,c});
    Grid x{};
    generate(x,0,0,0);
    check_local();
    check_cheap_pairs();
}
