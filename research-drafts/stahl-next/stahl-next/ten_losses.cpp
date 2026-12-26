// Exact integer calculation in ten-losses.md. Run with assertions on.
#include "loss_orbits.hpp"
#include <unordered_map>
#ifdef NDEBUG
#error Assertions are required
#endif

#ifdef MATCHING_EQUALITY
constexpr int R = 10;
#else
constexpr int R = 9;
#endif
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
int favorable, tested, kept;
vector<pair<int,int>> prices;
void vary(Word h, int margin, int c, int start) {
    ++tested;
    const auto &a = linear[0][half(h,0)], &b = linear[1][half(h,1)];
    int room = budget-(40-cost(h));
    int alpha = dot(a,a)+2*dot(a,b)+dot(b,b);
    if (room >= c && margin*room >= (16-R)*alpha*c) {
        ++kept;
        // At equality normalize immediately to reduce peak memory.
        Word key = R==10 ? Orbit::key(h) : h;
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

#ifdef MATCHING_EQUALITY
#include "ten_equality.hpp"
#endif

// Check the best possible allocation of net weights in the six
// directions. The parity of the 32 caps in a direction is common.
void losses(int d, const Edges &D) {
    ++expanded;
    int freq[6][64]{};
    Vec top{}, next{};
    int need = 3-d;
    for (int i = 0; i < 6; ++i) {
        for (int j = 0; j < 16; ++j) {
            int x = vertex[0][j], t = (H[x]+H[x^(1<<i)])/2;
            int v = int(D[i]>>(4*j) & 15)-1+32;
            ++freq[i][v+t];
            ++freq[i][v-t];
            top[i] = max(top[i],v+abs(t));
        }
        need += top[i]-32;
        next[i] = freq[i][top[i]];
    }
    assert(need%2 == 0);
    int paid = 0;
    while (need > 0) {
        int i = min_element(next.begin(),next.end())-next.begin();
        paid += next[i];
        if (paid > R) return;
        top[i] -= 2;
        next[i] += freq[i][top[i]];
        need -= 2;
    }
#ifdef MATCHING_EQUALITY
    assert(paid==R);
    Equality::check_all(d,D);
#else
    cerr << "Survivor at sign " << h << ", loss " << paid << endl;
    abort();
#endif
}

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
unordered_multimap<Code,int> lookup;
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

// Check one actual choice per exact vector sum directly on edges,
// independently of the packed counts and greedy allocation. The
// dynamic program gives each direction all reductions costing <= R.
void direct(int d) {
    int dp[6*R+1]{}, need = 3-d;
    for (int i = 0; i < 6; ++i) {
        Table caps;
        int j = 0;
        for (int x = 0; x < 64; ++x) if (!(x>>i & 1)) {
            int y = x^(1<<i), v = -1+(H[x]+H[y])/2;
            for (int k = 0; k < d; ++k) {
                Word f = atoms[groups[chosen[k]].first].f;
                v += at(f,x) != at(f,y);
            }
            caps[j++] = v;
        }
        int high = *max_element(caps.begin(),caps.end());
        need += high;
        for (int v : caps) assert((high-v)%2 == 0);
        for (int b = (i+1)*R; b > 0; --b) {
            int best = R+1;
            for (int l = max(0,b-i*R); l <= min(b,R); ++l) {
                int loss = dp[b-l];
                for (int v : caps) loss += max(0,l+(v-high)/2);
                best = min(best,loss);
            }
            dp[b] = best;
        }
    }
    assert(need > 0 && need%2 == 0 && (need > 12*R || dp[need/2] >= 10));
}
#ifdef MATCHING_EQUALITY
#include "ten_spread.hpp"
#endif

void complete(int d) {
    ++exact;
    direct(d);
#ifdef MATCHING_EQUALITY
    if (Spread::use(d)) return;
#endif
    expand(0,d,0,Edges{});
}

void prepare() {
    blocks.clear();
    groups.clear();
    pay.clear();
    lookup.clear();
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
            lookup.emplace(atoms[k].id,groups.size());
            groups.push_back({k,l,int(blocks.size())});
            pay.push_back(q);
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
    if (R == 10 ? (d >= 10 || sym[d].empty()) : (d >= 4 || p.end-p.first > 800))
        return true;
    const auto &a = atoms[groups[k].first];
    for (int u : sym[d]) {
        Code y = indexOf(Orbit::transform(a.f,u));
        if (y < a.id) return false;
        if (y == a.id) v.push_back(u);
    }
    return true;
}

void walk(int d, int start, int left, int slack, Code rem, const Qvec &q) {
    ++nodes;
#ifdef MATCHING_EQUALITY
    if (nodes%100000000==0)
        cout << nodes << " nodes, " << exact << " sums, " << expanded
             << " allocations, " << Spread::pruned << " prefixes pruned" << endl;
#endif
    if (!rem && q == Qvec{}) complete(d);
    if (left < 2 || start >= int(groups.size())) return;
    int first = groups[start].block, want = A*left-slack;
    if (blocks[first].best[left] < want || norm(q) > maxnorm[left]) return;
    // All ways of finishing with one term.
    auto range = lookup.equal_range(rem);
    for (auto it = range.first; it != range.second; ++it) {
        int k = it->second;
        if (k < start || pay[k] != q) continue;
        const auto &a = atoms[groups[k].first];
        if (a.c <= left && a.gap <= slack) {
            chosen[d] = k;
            complete(d+1);
        }
    }
    if (left < 4) return;
    for (int i = first; i < int(blocks.size()); ++i) {
        const auto &p = blocks[i];
        if (p.best[left] < want) break;
        if (p.c > left-2 || p.gap > slack) continue;
        if (A*p.c-p.gap+p.best[left-p.c] < want) continue;
        for (int k = max(p.first,start); k < p.end; ++k) if (keep(d,k,p)) {
            chosen[d] = k;
            walk(d+1,k,left-p.c,slack-p.gap,rem-atoms[groups[k].first].id,minusQ(q,pay[k]));
        }
    }
}

// Vary the magnitudes without changing the sign. left ignores the
// nonnegative change in J and the entire boundary term.
int u[32];
void magnitude(int start, int left, int t) {
    int total = 0;
    for (int x : vertex[0]) for (int i = 0; i < 6; ++i)
        total += abs(H[x]+H[x^(1<<i)]);
    assert(total%4 == 0);
    room = budget-total/4;
    int score = 0;
    Code rem = 0;
    Vec a{}, b{};
    for (int x = 0; x < 32; ++x) {
        score += qh[x]*H[x];
        rem += weight[x]*H[x];
        auto &v = __builtin_parity(x) ? b : a;
        for (int j = 0; j < 6; ++j) v[j] += H[x]*sign(x,j);
    }
    gapLimit = room*A-score;
    assert(gapLimit <= left);
    if (gapLimit >= 0 && room >= 2) {
        ++number[t];
        for (int x = 0; x < 32; ++x) qH[x] = entry(x,H[x],a,b);
        columns();
        prepare();
        sym[0].clear();
        if (t == 0 && atoms.size() >= 500)
            for (int i = 0; i < 2*int(Orbit::maps.size()); ++i)
                if (Orbit::transform(h,i) == h) sym[0].push_back(i);
        walk(0,0,room,gapLimit,rem,qH);
    }
    // Continue also through failed intermediate tests.
    for (int x = start; x < 32; ++x) if (2*u[x] <= left) {
        int y = 63-x, step = 2*at(h,x);
        H[x] += step;
        H[y] -= step;
        magnitude(x,left-2*u[x],t+1);
        H[x] -= step;
        H[y] += step;
    }
}

int main() {
    init();
    Orbit::build();
    indices();
    pack();
    auto signs = Signs::targets();
    int done = 0;
    for (auto [w,z] : signs) {
        h = w;
        A = 1024+z;
        qh = image(h);
        for (int x = 0; x < 64; ++x) H[x] = at(h,x);
        int gap = A*(budget-(40-cost(h)));
        for (int x = 0; x < 32; ++x) {
            gap -= H[x]*qh[x];
            u[x] = 32*budget;
            for (int i = 0; i < 6; ++i)
                u[x] += (16-R)*H[x]*sign(x,i)*(linear[0][half(h,0)][i]+linear[1][half(h,1)][i]);
            assert(u[x] > 0);
        }
        int least = *min_element(begin(u),end(u));
        assert(gap >= 0 && gap < 10*least); // at most four increments
        magnitude(0,gap,0);
        if (++done%100 == 0 || done+1 >= int(signs.size()))
            cout << done << " orbits, " << nodes << " nodes, " << exact
                 << " sums, " << expanded << " allocations" << endl;
    }
#ifdef MATCHING_EQUALITY
    assert(done == 4221);
    cout << Spread::large << " sums using spread, " << Spread::pruned
         << " prefixes pruned\n";
    cout << Equality::records << " equality collections and "
         << Equality::distributions << " optimal reductions\n";
#else
    assert(done == 1273 && number[0] == 1273 && number[1] == 242 && number[2] == 4);
    assert(nodes == 606828866 && exact == 195879 && expanded == 126042743);
#endif
    for (int i = 0; i < 32; ++i) if (number[i])
        cout << i << " increments: " << number[i] << " targets\n";
    cout << generated << " columns, " << retained << " after norm test\n";
}
