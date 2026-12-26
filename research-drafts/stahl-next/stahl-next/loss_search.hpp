#pragma once
// Common odd-sign search for the nine through twelve loss checks.
// Include after declaring R and including loss_orbits.hpp.
constexpr int budget = 24+R, maximum = budget-8;
constexpr int depth = maximum/2+1;
using Qvec = array<int,32>;
int maxnorm[maximum+1];

int cost(Word f) {
    return 16-dot(linear[0][half(f,0)],linear[1][half(f,1)])/16;
}

// 256 Q applied to a sign, or to a general odd function with the
// indicated sums of x_i F on the two halves of the 32 representatives.
int entry(int x, int f, const Vec &a, const Vec &b) {
    int v = 32*R*f, parity = __builtin_parity(x) ? -16 : 16;
    for (int i = 0; i < 6; ++i)
        v += sign(x,i)*(-R*(a[i]+b[i])+parity*(a[i]-b[i]));
    return v;
}
Qvec image(Word f) {
    Qvec q;
    const auto &a = linear[0][half(f,0)], &b = linear[1][half(f,1)];
    for (int x = 0; x < 32; ++x) q[x] = entry(x,at(f,x),a,b);
    return q;
}
int norm(const Qvec &q) {
    int n = 0;
    for (int v : q) n += abs(v);
    return n;
}
Qvec minusQ(Qvec q, const Qvec &v) {
    for (int x = 0; x < 32; ++x) q[x] -= v[x];
    return q;
}

namespace Signs {
map<Word,int> slope;
long long favorable, tested, kept;
vector<pair<int,int>> prices;
void vary(Word h, int margin, int c, int start) {
    ++tested;
    const auto &a = linear[0][half(h,0)], &b = linear[1][half(h,1)];
    int room = budget-(40-cost(h));
    int alpha = dot(a,a)+2*dot(a,b)+dot(b,b);
    if (room >= c && margin*room >= (16-R)*alpha*c) {
        ++kept;
        // At equality normalize immediately to reduce peak memory.
        Word key = R>=10 ? Orbit::key(h) : h;
        slope[key] = max(slope[key],(margin+c-1)/c);
    }
    for (int i = start; i < int(prices.size()); ++i) {
        auto [price,j] = prices[i];
        if (price > margin) break;
        vary(h^(Word(1)<<j),margin-price,c,i+1);
    }
}

map<Word,int> targets() {
    auto reps = representatives();
    assert(reps.size() == 37);
    for (int i : reps) for (int j = 0; j < words; ++j) {
        const auto &a = linear[0][i], &b = linear[1][j];
        if (dot(a,a) < dot(b,b)) continue;
        Word f = i|(Word(j)<<16);
        int c = cost(f);
        assert(c == 0 || c >= 2);
        if (!c || c > maximum) continue;
        Qvec q = image(f);
        maxnorm[c] = max(maxnorm[c],norm(q));
        int margin = norm(q)-1024*c;
        if (margin < 0) continue;
        ++favorable;
        Word h = 0;
        prices.clear();
        for (int x = 0; x < 32; ++x) {
            int k = __builtin_parity(x)*16+x/2;
            if (q[x] < 0) h |= Word(1)<<k;
            if (2*abs(q[x]) <= margin) prices.emplace_back(2*abs(q[x]),k);
        }
        sort(prices.begin(),prices.end());
        vary(h,margin,c,0);
    }
    // Maximum of the sum of norms with a budget, allowing unused cost.
    for (int i = 1; i <= maximum; ++i) {
        maxnorm[i] = max(maxnorm[i],maxnorm[i-1]);
        for (int j = 1; j < i; ++j)
            maxnorm[i] = max(maxnorm[i],maxnorm[j]+maxnorm[i-j]);
    }
    map<Word,int> out;
    for (auto [w,z] : slope) {
        Word k = Orbit::key(w);
        out[k] = max(out[k],z);
    }
    cout << favorable << " initial signs, " << tested << " pairs, " << kept
         << " passed, " << slope.size() << " signs, " << out.size() << " orbits\n";
    return out;
}
} // namespace Signs

// Linear index modulo 2^64 that vanishes on the coordinates.
// A hit always leads to an exact vector check.
using Code = uint64_t;
Code weight[32], part[4][256];
Code indexOf(Word w) {
    return part[0][w&255]+part[1][w>>8&255]+part[2][w>>16&255]+part[3][w>>24];
}
void indices() {
    Code seed = 0x5683d8b875a75b89ULL, moment[6]{};
    for (int x = 0; x < 32; ++x) {
        seed = seed*6364136223846793005ULL+1;
        weight[x] = seed;
        for (int i = 0; i < 6; ++i) moment[i] += sign(x,i)*seed;
    }
    for (int x = 0; x < 32; ++x) {
        weight[x] *= 32;
        for (int i = 0; i < 6; ++i) weight[x] -= sign(x,i)*moment[i];
    }
    for (int t = 0; t < 4; ++t) for (int k = 0; k < 256; ++k)
        for (int i = 0; i < 8; ++i)
            part[t][k] += weight[vertex[t/2][8*(t%2)+i]]*sign(k,i);
}

Word h;
int H[64], A, room, gapLimit;
Qvec qh, qH;
long long generated, retained, nodes, exact, expanded;
int number[32];

// Enumerate affordable single columns. With an even half fixed, the
// gap is affine in the odd half. Start at its minimum and pay each flip.
struct Atom {
    int c, gap;
    Word f;
    Code id;
    bool operator<(const Atom &o) const {
        if (gap*o.c != o.gap*c) return gap*o.c < o.gap*c;
        if (c != o.c) return c > o.c;
        return id < o.id;
    }
};
vector<Atom> atoms;
int fee[16];
void grow(Word f, int scaled, int start) {
    int c = cost(f);
    if (c && c <= room) {
        assert(scaled >= 0 && scaled%16 == 0);
        ++generated;
        if (norm(minusQ(qH,image(f))) <= maxnorm[room-c])
            atoms.push_back({c,scaled/16,f,indexOf(f)});
    }
    for (int i = start; i < 16; ++i) if (scaled+fee[i] <= 16*gapLimit)
        grow(f^(Word(1)<<(16+i)),scaled+fee[i],i+1);
}
void columns() {
    atoms.clear();
    for (int i = 0; i < words; ++i) {
        const auto &a = linear[0][i];
        Word f = i;
        int low = 256*A;
        for (int k = 0; k < 16; ++k) {
            low -= 16*sign(i,k)*qh[vertex[0][k]];
            int y = vertex[1][k], d = 16*qh[y];
            for (int j = 0; j < 6; ++j) d += A*sign(y,j)*a[j];
            low -= abs(d);
            fee[k] = 2*abs(d);
            if (d < 0) f |= Word(1)<<(16+k);
        }
        if (low <= 16*gapLimit) grow(f,low,0);
    }
    retained += atoms.size();
    sort(atoms.begin(),atoms.end());
}

// For every possible half store six words of 16 nibbles. In direction
// i, nibble j is the sign bit at the corresponding end of the edge
// from the j-th even representative. XOR gives the changes.
using Edges = array<uint64_t,6>;
Edges endpoint[2][words];
void pack() {
    for (int i = 0; i < 6; ++i) for (int j = 0; j < 16; ++j) {
        int x = vertex[0][j], y = x^(1<<i);
        if (y>>5) y ^= 63;
        for (int w = 0; w < words; ++w) {
            endpoint[0][w][i] |= uint64_t(w>>j & 1)<<(4*j);
            int bit = (w>>(y/2) & 1)^(i == 5);
            endpoint[1][w][i] |= uint64_t(bit)<<(4*j);
        }
    }
}

void losses(int d, const Edges &D);

// Within a fixed cost and gap, group signs with the same index and
// check that they really have identical images. Keep all variants.
struct Block {
    int c, gap, first, end, best[maximum+1];
};
struct Group {
    int first, end, block;
};
vector<Block> blocks;
vector<Group> groups;
vector<Qvec> pay;
// Cheap linked lists for the exact last summand test. For the
// largest orbit keep only a prefix of the 32-entry vectors.
vector<int> head, sibling;
int bits;
int bucket(Code v) {
    return ((v^(v>>32))*0x9e3779b97f4a7c15ULL)>>(64-bits);
}
Qvec payment(int k) {
    return k<int(pay.size()) ? pay[k] : image(atoms[groups[k].first].f);
}
int chosen[depth];
void expand(int t, int d, int start, const Edges &D) {
    if (t == d) {
        losses(d,D);
        return;
    }
    int k = chosen[t];
    for (int i = max(start,groups[k].first); i < groups[k].end; ++i) {
        Word f = atoms[i].f;
        const auto &e = endpoint[0][half(f,0)], &o = endpoint[1][half(f,1)];
        Edges z;
        for (int j = 0; j < 6; ++j) z[j] = D[j]+(e[j]^o[j]);
        expand(t+1,d,i,z);
    }
}

void prepare() {
    blocks.clear();
    groups.clear();
    pay.clear();
    assert(atoms.size()<(1U<<30));
    bits=1;
    while ((1U<<bits) < atoms.size()) ++bits;
    head.assign(1U<<bits,-1);
    sibling.clear();
    sibling.reserve(atoms.size());
    groups.reserve(atoms.size());
    for (int i = 0; i < int(atoms.size()); ) {
        int j = i+1;
        while (j < int(atoms.size()) && atoms[j].c == atoms[i].c
               && atoms[j].gap == atoms[i].gap) ++j;
        int first = groups.size();
        for (int k = i; k < j; ) {
            int l = k+1;
            Qvec q = image(atoms[k].f);
            while (l < j && atoms[l].id == atoms[k].id) {
                assert(q == image(atoms[l].f));
                ++l;
            }
            int &b=head[bucket(atoms[k].id)];
            sibling.push_back(b);
            b=groups.size();
            groups.push_back({k,l,int(blocks.size())});
            if (pay.size()<(1U<<18)) pay.push_back(q);
            k = l;
        }
        blocks.push_back({atoms[i].c,atoms[i].gap,first,int(groups.size()),{}});
        i = j;
    }
    // Largest score using this suffix of blocks with repetition.
    for (int i = int(blocks.size())-1; i >= 0; --i) {
        auto &p = blocks[i];
        for (int j = 0; j <= room; ++j) {
            p.best[j] = i+1 < int(blocks.size()) ? blocks[i+1].best[j] : 0;
            if (j >= p.c) p.best[j] = max(p.best[j],A*p.c-p.gap+p.best[j-p.c]);
        }
    }
}

// Use a symmetry only when it fixes H and all preceding indices.
// It suffices to compare the next index, even before re-sorting.
vector<int> sym[depth];
bool keep(int d, int k, const Block &p) {
    auto &v = sym[d+1];
    v.clear();
    if (R >= 10 ? (d >= 10 || sym[d].empty()) : (d >= 4 || p.end-p.first > 800))
        return true;
    const auto &a = atoms[groups[k].first];
    for (int u : sym[d]) {
        Code y = indexOf(Orbit::transform(a.f,u));
        if (y < a.id) return false;
        if (y == a.id) v.push_back(u);
    }
    return true;
}
