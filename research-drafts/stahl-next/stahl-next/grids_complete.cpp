// Check the disjoint-pair obstruction in Grids-Complete.md. C++20.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>
using namespace std;

using Mask = uint64_t;
constexpr Mask bit(int i) { return Mask{1} << i; }
constexpr Mask all = bit(56)-1;
array<Mask,56> neighbors;
array<Mask,70> sides;  // triple sets of four-sets in increasing mask order
using Perm = array<int,56>;
vector<Perm> group;

void initialize() {
    array<int,56> triple;
    array<int,256> index{};
    int j = 0;
    for (unsigned x=0; x<256; ++x) if (popcount(x)==3) {
        index[x] = j;
        triple[j++] = x;
    }
    for (int i=0; i<56; ++i)
        for (int k=0; k<56; ++k)
            if (!(triple[i]&triple[k])) neighbors[i] |= bit(k);
    j = 0;
    for (unsigned x=0; x<256; ++x) if (popcount(x)==4) {
        for (int i=0; i<56; ++i)
            if (!(triple[i]&~x)) sides[j] |= bit(i);
        ++j;
    }

    array<int,8> p;
    iota(p.begin(),p.end(),0);
    do {
        Perm image;
        for (int i=0; i<56; ++i) {
            int x = 0;
            for (int k=0; k<8; ++k)
                if (triple[i] & bit(k)) x |= bit(p[k]);
            image[i] = index[x];
        }
        group.push_back(image);
    } while (next_permutation(p.begin(),p.end()));
}

Mask permute(Mask a, const Perm& p) {
    Mask b=0;
    for (; a; a&=a-1) b |= bit(p[countr_zero(a)]);
    return b;
}

Mask neighborhood(Mask a) {
    Mask b=0;
    for (; a; a&=a-1) b |= neighbors[countr_zero(a)];
    return b;
}

// Is there an intersecting subfamily of size at least need?
bool enough(Mask a, int need) {
    if (need <= 0) return true;
    if (popcount(a) < need) return false;
    int degree=0, j=0;
    for (Mask b=a; b; b&=b-1) {
        int i=countr_zero(b), d=popcount(neighbors[i]&a);
        if (d>degree) degree=d, j=i;
    }
    if (!degree) return true;
    // Include j (which becomes isolated), or delete j.
    return enough(a&~neighbors[j],need) || enough(a^bit(j),need);
}

struct Row {
    Mask family, seen;
    int id;
};
vector<Row> rows, reps;
vector<vector<int>> stabilizers;

void build() {
    unordered_set<Mask> known;
    auto add = [&](Mask a) {
        if (known.contains(a)) return;
        Mask f = 0;
        for (Mask b=all^a; b; b&=b-1) {
            int i = countr_zero(b);
            if (!(neighbors[i]&~a)) f |= bit(i);
        }
        assert(neighborhood(f)==a);
        int id = reps.size();
        reps.push_back({f,a,id});
        stabilizers.emplace_back();
        for (int j=0; j<(int)group.size(); ++j) {
            Mask c=permute(a,group[j]);
            if (c==a) stabilizers.back().push_back(j);
            if (known.insert(c).second)
                rows.push_back({permute(f,group[j]),c,id});
        }
    };
    add(0);
    for (int j=0; j<(int)reps.size(); ++j) {
        Mask a=reps[j].seen;
        for (Mask b=all^a; b; b&=b-1)
            add(a|neighbors[countr_zero(b)]);
    }
}

vector<Mask> original(Row x) {
    vector<Mask> result;
    for (Mask f=x.family; ; f=(f-1)&x.family) {
        if (neighborhood(f)==x.seen) result.push_back(f);
        if (!f) break;
    }
    return result;
}

long long pairs_seen=0, originals=0, examined=0, six=0, cuts=0, blue=0, survivors=0;

// A doubled side can face S only if this test passes.
bool eligible(Mask S, Mask G, Mask R, Mask H) {
    return !(S&~H) && (!(S&G) || !(S&R));
}

void test(Mask G, Mask R, Mask J, Mask Z) {
    ++examined;
    Mask H=G|R|Z, possible=0;
    int c=0, e=0;
    for (int i=0; i<35; ++i) {
        Mask x=sides[i], y=sides[69-i];
        bool a=eligible(x,G,R,H), b=eligible(y,G,R,H);
        if (a) possible |= x;
        if (b) possible |= y;
        c += a || b;
        e += !(x&~Z) || !(y&~Z);
    }
    int m=popcount(possible & (G|R));
    if (m<6) return;
    ++six;

    for (int delta=0; delta<=29-popcount(Z); ++delta) {
        if (65-e+min(70-c-delta,49)-m > 89) continue;
        ++cuts;
        int d=29-popcount(Z)-delta;
        Mask P=0;
        for (Mask q=Z; q; q&=q-1) {
            Mask v=bit(countr_zero(q));
            int bad=0;
            for (Mask S:sides)
                if ((S&v) && !eligible(S,G,R,H)) ++bad;
            if (bad<=delta) P |= v;
        }
        int remaining=d-popcount(J&~P);
        if (remaining<0) continue;
        ++blue;
        int k=0;
        for (Mask S:sides)
            if (!(S&~Z) && popcount(S&~(P|J))<=remaining) ++k;
        if (k>=5-remaining) ++survivors;
    }
}

void extend(Mask G, Mask R, Mask J, Mask Z, Mask more, int left) {
    test(G,R,J,Z);
    if (left>0)
        for (; more; more&=more-1) {
            Mask v=bit(countr_zero(more));
            extend(G,R,J,Z|v,more^v,left-1);
        }
}

void check(Row x, Row y) {
    Mask J=x.seen & y.seen;
    Mask a=x.seen & ~y.family, b=y.seen & ~x.family;
    if (popcount(a|b)>29 || !enough(J,popcount(a)+popcount(b)-29)) return;
    for (int j:stabilizers[x.id])
        if (permute(y.family,group[j])<y.family) return;
    ++pairs_seen;
    for (Mask G:original(x)) for (Mask R:original(y)) {
        if ((G&R) || popcount(G|R)<6) continue;
        Mask potential=0;
        for (Mask S:sides) if (!(S&G) || !(S&R)) potential |= S;
        if (popcount((G|R)&potential)<6) continue;
        Mask Z=(x.seen|y.seen)&~(G|R);
        int left=29-popcount(Z);
        while (left>=0 && !enough(J,popcount(J)+popcount(Z)+left-29))
            --left;
        if (left<0) continue;
        ++originals;
        extend(G,R,J,Z,all&~(G|R|Z),left);
    }
}

int main() {
    initialize();
    build();
    cout << rows.size() << " closures, " << reps.size() << " orbits\n";
    for (Row x:reps) {
        int g=popcount(x.family);
        if (popcount(x.seen)-g>29) continue;
        for (Row y:rows) {
            int r=popcount(y.family);
            if (r>g || (r==g && x.id<y.id)) continue;
            if (popcount(x.family|y.family)>=6) check(x,y);
        }
    }
    cout << pairs_seen << " pairs, " << originals << " originals, "
         << examined << " choices of Z, " << six << " allowing six\n"
         << cuts << " passing cut count, " << blue << " passing blue count, "
         << survivors << " survivors\n";
    return survivors!=0;
}
