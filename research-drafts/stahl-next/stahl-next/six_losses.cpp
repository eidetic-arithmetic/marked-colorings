// Finite tests in six-losses.md, entirely in integers.
#include "cube_signs.hpp"
#include <cstdint>
#include <set>
using Word = uint32_t;
constexpr int budget = 29; // eight times the threshold
constexpr int maximum = budget-8;

int half(Word h, int e) { return h>>(16*e) & 65535; }
int at(Word h, int x) {
    int flip = x>>5;
    if (flip) x ^= 63;
    return sign(half(h,__builtin_parity(x)), x/2)*(flip ? -1 : 1);
}
Vec changes(Word h) {
    Vec r{};
    for (int x : vertex[0]) for (int i = 0; i < 6; ++i)
        r[i] += at(h,x) != at(h,x^(1<<i));
    return r;
}

struct Target {
    int J, t;
    Vec r; // distinguished coordinate first
};
const Target target[] = {
    {8,16,{0,16,16,16,16,16}},
    {10,15,{1,15,15,15,15,15}},
    {11,14,{2,14,14,14,14,16}},
    {12,14,{2,14,14,14,14,14}},
    {13,14,{0,14,14,14,14,14}}
};
int generated, kept[5], spread, small, large;

// If H differs from h, at least one antipodal pair increases
// in magnitude by two. Charge two increments, or the unique
// increment together with its incident changing edges.
int extra(Word h, const Vec &a, const Vec &b) {
    int one = 10000, two = 10000;
    for (int x = 0; x < 32; ++x) {
        int m = 29*32, d = 0;
        for (int i = 0; i < 6; ++i) {
            m += 11*at(h,x)*sign(x,i)*(a[i]+b[i]);
            d += at(h,x) != at(h,x^(1<<i));
        }
        assert(m > 0);
        one = min(one,m+256*d);
        two = min(two,2*m);
    }
    return 2*min(one,two); // scale 8192
}

// Test a possible maximizer of the surplus divided by the cost.
void candidate(Word f, Word h, int surplus, int cost) {
    ++generated;
    const Vec &a = linear[0][half(h,0)], &b = linear[1][half(h,1)];
    int J = 24+dot(a,b)/16;
    int room = 1024*(budget-J);
    if (room < cost) return;
    int alpha = dot(a,a)+2*dot(a,b)+dot(b,b); // scale 1024
    int64_t available = int64_t(room)*surplus;
    if (available < int64_t(11*alpha)*cost) return;
    assert(available < int64_t(11*alpha+extra(h,a,b))*cost);

    Vec fifth{};
    for (int i = 0; i < 6; ++i) fifth[i] = abs(a[i]-b[i])/2;
    int i = max_element(fifth.begin(), fifth.end())-fifth.begin();
    if (fifth[i] == 5) {
        assert(J == 15 && alpha == 24 && cost == 2048 && surplus == 72);
        assert(count(fifth.begin(),fifth.end(),5) == 6);
        // All positive surplus terms in this case have the same
        // oriented point y, given by the signs of the linear part.
        int y = 0;
        for (int j = 0; j < 6; ++j) {
            assert(abs(a[j]+b[j]) == 2);
            if (a[j]+b[j] < 0) y |= 1<<j;
        }
        const Vec &u = linear[0][half(f,0)], &v = linear[1][half(f,1)];
        int residual = 32*at(f,y);
        for (int j = 0; j < 6; ++j) residual -= sign(y,j)*(u[j]+v[j]);
        assert(at(h,y) == 1 && residual == 52);
        ++spread;
        return;
    }
    Vec r = changes(h);
    swap(r[0],r[i]);
    sort(r.begin()+1,r.end());
    for (int j = 0; j < 5; ++j) {
        const auto &z = target[j];
        if (J == z.J && fifth[i] == z.t && r == z.r) {
            ++kept[j];
            return;
        }
    }
    assert(false);
}

void vary(Word f, Word h, int start, int surplus, int cost, const Table &magnitude) {
    candidate(f,h,surplus,cost);
    for (int x = start; x < 32; ++x) if (2*magnitude[x] <= surplus) {
        int bit = 16*__builtin_parity(x)+x/2;
        vary(f,h^(Word(1)<<bit),x+1,surplus-2*magnitude[x],cost,magnitude);
    }
}

void test(Word f, const Vec &a, const Vec &b, int cost) {
    Table magnitude{};
    Word h = 0;
    int norm = 0;
    for (int x = 0; x < 32; ++x) {
        int e = __builtin_parity(x);
        int q = 160*at(f,x); // 256 Qf
        int residual = 32*at(f,x);
        for (int i = 0; i < 6; ++i) {
            q += sign(x,i)*(-5*(a[i]+b[i])+(e ? -16 : 16)*(a[i]-b[i]));
            residual -= sign(x,i)*(a[i]+b[i]);
        }
        assert(3*abs(residual)*256 <= 20*cost);
        magnitude[x] = abs(q);
        norm += abs(q);
        if (q < 0) h |= Word(1)<<(16*e+x/2);
    }
    if (norm < cost) return;
    if (cost == 2048) {
        assert(norm-cost == 72);
        for (int m : magnitude) assert(m == 0 || m >= 44);
        assert(find(magnitude.begin(),magnitude.end(),44) != magnitude.end());
        ++small;
    } else {
        assert(cost == 7168 && norm-cost == 896);
        assert(*min_element(magnitude.begin(),magnitude.end()) == 52);
        const Vec &u = linear[0][half(h,0)], &v = linear[1][half(h,1)];
        bool monomial = false;
        for (int i = 0; i < 6; ++i) if (abs(u[i]-v[i]) == 32) monomial = true;
        assert(monomial);
        ++large;
    }
    vary(f,h,0,norm-cost,cost,magnitude);
}

struct Atom {
    int c, t;
    Vec r;
    bool operator<(const Atom &other) const {
        if (c != other.c) return c < other.c;
        if (t != other.t) return t < other.t;
        return r < other.r;
    }
};
int best[maximum+1];
set<Atom> pool;

void collect(Word f, const Vec &a, const Vec &b, int c) {
    for (int i = 0; i < 6; ++i) {
        int t = abs(a[i]-b[i])/2;
        bool useful = false;
        for (const auto &z : target) {
            int left = budget-z.J-c;
            if (left >= 0 && t+best[left] >= z.t) useful = true;
        }
        if (!useful) continue;
        Vec r = changes(f);
        swap(r[0],r[i]);
        sort(r.begin()+1,r.end());
        pool.insert({c,t,r});
    }
}

void inputs() {
    init();
    auto reps = representatives();
    assert(reps.size() == 37);
    for (int pass = 0; pass < 2; ++pass) {
        for (int f : reps) for (int g = 0; g < words; ++g) {
            const Vec &a = linear[0][f], &b = linear[1][g];
            if (dot(a,a) < dot(b,b)) continue;
            assert(dot(a,b)%16 == 0);
            int c = 16-dot(a,b)/16;
            if (c == 0 || c > maximum) continue;
            assert(c > 0);
            Word w = f|(Word(g)<<16);
            if (!pass) {
                test(w,a,b,c*1024);
                for (int i = 0; i < 6; ++i) best[c] = max(best[c],abs(a[i]-b[i])/2);
            } else collect(w,a,b,c);
        }
        if (!pass) for (int c = 1; c <= maximum; ++c)
            for (int k = 1; k < c; ++k) best[c] = max(best[c],best[k]+best[c-k]);
    }
    cout << "profiles " << small << ' ' << large << ", tested " << generated
         << ", spread " << spread << ", near";
    for (int k : kept) cout << ' ' << k;
    cout << endl;
}

struct Search {
    Target z;
    vector<Atom> rows;
    vector<int> chosen;
    int solutions = 0, survivors = 0;

    bool feasible(int j, const Vec &r, int total, int remaining, int losses) {
        if (j == 6) return remaining == 0;
        // u_j is at most 5. The other directions sum to at most 5.
        for (int u = total-5; u <= 5; ++u) {
            if ((r[j]-z.r[j]-2*u)%16) continue;
            int spent = max(0,u)+max(0,u+z.r[j]-16);
            if (spent <= losses && feasible(j+1,r,total,remaining-u,losses-spent)) return true;
        }
        return false;
    }

    void search(int first, int room, int goal, Vec r) {
        if (!goal) {
            ++solutions;
            int total = 5-room;
            if (feasible(0,r,total,total,5)) {
                ++survivors;
                assert(z.J == 8 && chosen.size() == 3);
                for (int j = 0; j < 3; ++j) {
                    auto &a = rows[chosen[j]];
                    Vec expected = j ? Vec{0,6,6,6,6,6} : Vec{10,4,4,4,4,4};
                    assert(a.c == 7 && a.t == (j ? 6 : 4) && a.r == expected);
                }
            }
        }
        for (int k = first; k < int(rows.size()); ++k) {
            const auto &a = rows[k];
            if (a.c > room) break;
            if (abs(goal-a.t) > best[room-a.c]) continue;
            Vec s = r;
            for (int i = 0; i < 6; ++i) s[i] += a.r[i];
            chosen.push_back(k);
            search(k,room-a.c,goal-a.t,s);
            chosen.pop_back();
        }
    }

    void run() {
        int room = budget-z.J;
        for (auto a : pool) if (a.c <= room) {
            int bound = best[room-a.c];
            if (a.t+bound < z.t) continue;
            do {
                rows.push_back(a);
                if (a.t && bound-a.t >= z.t) rows.push_back({a.c,-a.t,a.r});
            } while (next_permutation(a.r.begin()+1,a.r.end()));
        }
        search(0,room,z.t,{});
        cout << "8J " << z.J << ", atoms " << rows.size() << ", collections "
             << solutions << ", survivors " << survivors << endl;
    }
};

int main() {
    inputs();
    for (auto z : target) {
        Search s{};
        s.z = z;
        s.run();
    }
}
