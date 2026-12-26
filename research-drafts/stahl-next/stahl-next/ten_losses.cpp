// Integer checks for ten-losses.md, Matching-46.md and Eleven-Deficits.md. Run with assertions on.
#include "loss_orbits.hpp"
#ifdef NDEBUG
#error Assertions are required
#endif

#if defined(MATCHING_ELEVEN)
#define MATCHING_EQUALITY
constexpr int R = 11;
#elif defined(MATCHING_EQUALITY)
constexpr int R = 10;
#else
constexpr int R = 9;
#endif
#include "loss_search.hpp"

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
    assert(paid>=10);
    Equality::check_all(d,D);
#else
    cerr << "Survivor at sign " << h << ", loss " << paid << endl;
    abort();
#endif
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
    for (int k=head[bucket(rem)]; k>=0; k=sibling[k]) {
        if (k < start || atoms[groups[k].first].id != rem || payment(k) != q) continue;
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
            walk(d+1,k,left-p.c,slack-p.gap,rem-atoms[groups[k].first].id,minusQ(q,payment(k)));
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
        assert(gap >= 0 && gap < (R==11 ? 18 : 10)*least);
        magnitude(0,gap,0);
        if (++done%100 == 0 || done+1 >= int(signs.size()))
            cout << done << " orbits, " << nodes << " nodes, " << exact
                 << " sums, " << expanded << " allocations" << endl;
    }
#ifdef MATCHING_EQUALITY
    assert(done == (R==11 ? 12400 : 4221));
    cout << Spread::large << " sums using spread, " << Spread::pruned
         << " prefixes pruned\n";
    cout << Equality::records << " collections and "
         << Equality::distributions << " reductions\n";
    if (R==11) cout << Equality::sizes[10] << " layers, "
                    << Equality::sizes[11] << " layers plus one\n";
#else
    assert(done == 1273 && number[0] == 1273 && number[1] == 242 && number[2] == 4);
    assert(nodes == 606828866 && exact == 195879 && expanded == 126042743);
#endif
    for (int i = 0; i < 32; ++i) if (number[i])
        cout << i << " increments: " << number[i] << " targets\n";
    cout << generated << " columns, " << retained << " after norm test\n";
}
