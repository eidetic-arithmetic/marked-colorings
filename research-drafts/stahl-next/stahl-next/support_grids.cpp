// Simultaneous ordinary witnesses on two sides. See Six-Point-Support.md.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <initializer_list>
#include <vector>
using namespace std;

using Mask = uint64_t;
constexpr int FIXED = 128;   // a point outside the free points
constexpr int STATIC = 256;  // a name outside the natural lists and reading
constexpr int MAX = 70;
using Domains = array<Mask, MAX>;

int size_of(int x) { return __builtin_popcount(x); }
int first(Mask x) { return __builtin_ctzll(x); }
int magnitude(int x) { return x < 0 ? -x : x; }

struct State {
    int h, error;  // signed location, positive for surplus
    bool ordinary() const {
        return !error && (size_of(h) == 1 || size_of(h) == 2);
    }
    bool exceptional() const { return error > 0 && (h == 2 || h == 8); }
    int offset() const { return size_of(h) - 1 + (error > 0) - (error < 0); }
};

struct Problem {
    int top, half = 0;          // first half has fixed free rank
    int position[MAX] = {};     // actual masks on both sides
    int difference[MAX][MAX] = {};
    vector<State> states[MAX];
    Domains initial{};
    Mask allowed[MAX][MAX][64] = {};

    int opposite(int i) const { return i < half ? i + half : i - half; }
    bool cross(int i, int j) const { return (i < half) != (j < half); }
    int distance(int i, int j) const {
        return size_of(position[i] ^ position[j]) / 2;
    }
    static bool shared(State a, State b) {
        return a.error && magnitude(a.error) == magnitude(b.error);
    }

    int excess(int i, State a, int j, State b, bool same = false) const {
        int e = size_of(a.h ^ b.h);
        if (!same)
            for (int p : {a.error, b.error})
                if (p) e += (difference[i][j] & magnitude(p)) ? -1 : 1;
        return e;
    }

    bool pair_test(int i, State a, int j, State b, bool same) const {
        int d = distance(i, j), e = excess(i, a, j, b, same);
        if (cross(i, j)) {
            if (e < (d == 3) || (d != 3 && e > 3)) return false;
            if (d == 3 && ((a.exceptional() && !b.ordinary()) ||
                           (b.exceptional() && !a.ordinary()))) return false;
            if (d == 2 && e == 0)
                return a.offset() == b.offset() && (a.offset() == 0 || a.offset() == 1);
            return true;
        }
        if (e > d) return false;
        if (d != 1) return true;
        int delta = b.offset() - a.offset();
        if (e + delta > 2 * (1 - a.offset()) || e - delta > 2 * a.offset())
            return false;
        if ((!a.error && !a.ordinary() && b.ordinary()) ||
            (!b.error && !b.ordinary() && a.ordinary())) return false;
        return true;
    }

    // Check i -> j and -j -> -i when the two starts have known zero excess.
    bool steps(int i, State a, State anti_a, int j, State b, State anti_b) const {
        int I = opposite(i), J = opposite(j);
        if (shared(a, anti_b) || excess(i, a, J, anti_b) != 0) return true;
        int z = a.offset();
        if (b.offset() != 1 - z || anti_a.offset() != 1 - z) return false;
        auto full = [&](int u, State x, int v, State y) {
            return excess(u, x, v, y) == 1 ||
                   (shared(x, y) && excess(u, x, v, y, true) == 1);
        };
        if (!full(i, a, j, b) || !full(J, anti_b, I, anti_a)) return false;
        if (z == 0 && (a.h & ~b.h) != (anti_b.h & ~anti_a.h)) return false;
        if (z == 1 && (b.h & ~a.h) != (anti_a.h & ~anti_b.h)) return false;
        if (!a.ordinary() || !anti_b.ordinary()) return true;

        // At an ordinary contact the two target steps differ by their extras.
        if (b.ordinary() && anti_a.ordinary() && b.h == anti_a.h) return false;
        int mark = z ? (position[i] & ~position[j]) : -(position[j] & ~position[i]);
        for (State t : {b, anti_a})
            if (!t.ordinary() && t.error != mark &&
                !(a.h == 10 && t.error == -STATIC)) return false;
        if (!b.ordinary() && !anti_a.ordinary() &&
            (b.h != anti_a.h || b.error != anti_a.error)) return false;
        return true;
    }

    Problem(int bits, initializer_list<int> ordinary, int rank = 3) : top((1 << bits) - 1) {
        for (int x = 0; x <= top; ++x)
            if (size_of(x) == rank) position[half++] = x;
        assert(2 * half <= MAX);
        for (int i = 0; i < half; ++i)
            position[opposite(i)] = top ^ position[i];

        for (int i = 0; i < 2 * half; ++i) {
            auto &s = states[i];
            for (int h : ordinary) s.push_back({h, 0});
            for (int h : {0, 11, 14}) s.push_back({h, 0});
            for (int p = 1; p <= STATIC; p *= 2) {
                if (p > top && p < FIXED) continue;
                if (!(p & position[i])) {
                    for (int h : {0, 10}) s.push_back({h, p});
                    if (p != STATIC)
                        for (int h : {1, 4, 2, 8}) s.push_back({h, p});
                }
                if ((p & position[i]) || p >= FIXED) {
                    s.push_back({10, -p});
                    if (p != STATIC)
                        for (int h : {11, 14}) s.push_back({h, -p});
                }
            }
            assert(s.size() < 64);
            initial[i] = (Mask(1) << s.size()) - 1;
        }
        for (int i = 0; i < 2 * half; ++i)
            for (int j = 0; j < 2 * half; ++j) {
                difference[i][j] = (position[i] ^ position[j]) | (cross(i,j) ? FIXED : 0);
                for (size_t h = 0; h < states[i].size(); ++h)
                    for (size_t k = 0; k < states[j].size(); ++k) {
                        State x = states[i][h], y = states[j][k];
                        if (i == j ? h == k :
                            pair_test(i, x, j, y, false) ||
                            (shared(x,y) && pair_test(i, x, j, y, true)))
                            allowed[i][j][h] |= Mask(1) << k;
                    }
            }
    }

    bool place(Domains &r, bool right, int w, State t) const {
        for (int i = right * half; i < (right + 1) * half; ++i) {
            if (position[i] != w) continue;
            for (size_t h = 0; h < states[i].size(); ++h) {
                State x = states[i][h];
                if (x.h != t.h || x.error != t.error) continue;
                for (int j = 0; j < 2 * half; ++j) {
                    r[j] &= allowed[i][j][h];
                    if (!r[j]) return false;
                }
                return true;
            }
            return false;
        }
        assert(false);
        return false;
    }

    bool supported(const Domains &r, int i, int h, int k, int j) const {
        int I = opposite(i), J = opposite(j);
        Mask left = r[j] & allowed[i][j][h] & allowed[I][j][k];
        Mask right = r[J] & allowed[i][J][h] & allowed[I][J][k];
        for (Mask a = left; a; a &= a - 1)
            for (Mask b = right & allowed[j][J][first(a)]; b; b &= b - 1) {
                if (distance(i,j) != 1) return true;
                State x = states[i][h], u = states[I][k];
                State y = states[j][first(a)], v = states[J][first(b)];
                if (steps(i,x,u,j,y,v) && steps(j,y,v,i,x,u)) return true;
            }
        return false;
    }

    bool prune(Domains &r) const {
        bool changed = true;
        while (changed) {
            changed = false;
            for (int i = 0; i < half; ++i) {
                int I = opposite(i);
                Mask left = 0, right = 0;
                for (Mask a = r[i]; a; a &= a - 1)
                    for (Mask b = r[I] & allowed[i][I][first(a)]; b; b &= b - 1) {
                        int h = first(a), k = first(b);
                        if ((left >> h & 1) && (right >> k & 1)) continue;
                        bool keep = true;
                        for (int j = 0; j < half; ++j)
                            if (j != i && !supported(r, i, h, k, j)) {
                                keep = false;
                                break;
                            }
                        if (keep) {
                            left |= Mask(1) << h;
                            right |= Mask(1) << k;
                        }
                    }
                if (!left || !right) return false;
                if (r[i] != left || r[I] != right) changed = true;
                r[i] = left;
                r[I] = right;
            }
        }
        return true;
    }
};

#ifndef SUPPORT_GRIDS_LIBRARY
void incident() {
    for (int rank : {2,3}) for (auto triple : {array<int,3>{1,4,5}, {2,8,10}, {2,4,6}, {5,9,1}, {6,10,2}}) {
        auto [a,b,c] = triple;
        Problem p(6, {a,b,c}, rank);
        int total = 0, viable = 0, final = 0;
        for (int i = p.half; i < 2*p.half; ++i)
            for (int j = p.half; j < 2*p.half; ++j) {
                if (p.distance(i,j) != 2) continue;
                ++total;
                Domains r = p.initial;
                if (!p.place(r,false,rank == 2 ? 3 : 7,{a,0}) || !p.place(r,false,rank == 2 ? 12 : 25,{b,0}) ||
                    !p.place(r,true,p.position[i],{a,0}) ||
                    !p.place(r,true,p.position[j],{b,0})) continue;
                ++viable;
                if (p.prune(r)) ++final;
            }
        printf("incident %d  %d %d %d   %d %d %d\n",rank,a,b,c,total,viable,final);
        assert(!final);
    }
}

// A complete grid from the singleton a at x to the pair bc at y.
bool grid(const Problem &p, Domains &r, bool right, int x, int y,
          int a, int b, int c, int mode, int e) {
    if (!p.place(r,right,x,{a,0}) || !p.place(r,right,y,{b+c,0})) return false;
    for (int f = x & ~y; f; f &= f-1)
        for (int g = y & ~x; g; g &= g-1) {
            int i = f & -f, j = g & -g;
            State u{a+b,0}, v{b,0};
            if (mode == 1) {
                if (j == e) v = {0,e};
                else u = {a,e};
            }
            if (mode == 2) {
                if (j == e) u = {a+b+c,-e};
                else v = {b+c,-e};
            }
            if (!p.place(r,right,x^i^j,u) || !p.place(r,right,y^i^j,v)) return false;
        }
    return true;
}

void nonincident() {
    for (int n : {6,7}) {
        Problem p(n,{1,2,4,8,5,6,9,10});
        for (auto path : {array<int,3>{1,4,2}, {1,8,2}, {2,8,1}, {2,4,1}})
            for (bool rev : {false,true}) {
                auto [a,b,c] = path;
                int total = 0, placed = 0, supported = 0;
                for (int i = 0; i < p.half; ++i)
                    for (int j = 0; j < p.half; ++j) {
                        int x = p.position[i], y = p.position[j];
                        if (x & y) continue;
                        int f = p.top ^ x ^ y;
                        for (int h : {0,1,2}) for (int k : {0,1,2})
                            for (int g = k ? y : 128; g; g &= g-1) {
                                ++total;
                                int e = g & -g;
                                Domains r = p.initial;
                                if (!grid(p,r,false,7,56,a,b,c,h,8) ||
                                    !grid(p,r,true,x|f,y|f,rev?c:a,b,rev?a:c,k,e)) continue;
                                if (rev) {
                                    // No ordinary a on the right, or opposite the chosen ab.
                                    for (int w = 0; w < 2*p.half; ++w)
                                        if (w >= p.half || w == i)
                                            for (size_t l = 0; l < p.states[w].size(); ++l)
                                                if (p.states[w][l].h == a && !p.states[w][l].error)
                                                    r[w] &= ~(Mask(1) << l);
                                    if (!r[i]) continue;
                                }
                                ++placed;
                                if (!p.prune(r)) continue;
                                ++supported;
                                // This point is required in J by +e at L and in I by -e at LPQ.
                                assert(n == 7 && !rev && a == 1 && b == 8 && c == 2 &&
                                       h == 1 && k == 2 && e == 8 && x == 112 &&
                                       (y == 11 || y == 13 || y == 14));
                            }
                    }
                printf("nonincident %d %d  %d %d %d   %d %d %d\n",n,rev,a,b,c,total,placed,supported);
            }
    }
}

int main() {
    incident();
    nonincident();
}
#endif
