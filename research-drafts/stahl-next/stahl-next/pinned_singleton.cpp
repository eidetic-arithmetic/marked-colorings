// Local singleton lemma in Pinned-Singleton.md. C++17, assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error "Run with assertions enabled"
#endif

using namespace std;
constexpr int ground = 4095, e = 1024, f = 2048;
constexpr int all = 15;
int low(int x) { return x & -x; }
int size_of(int x) { return __builtin_popcount(x); }
int first(int x) { return __builtin_ctz(x); }

// Index 0 for the member, then the exterior parts in order p,q,x,y.
// Allowed colors of a five-set are the bits 1,2,4,8, respectively.
using Member = array<int,5>;
vector<int> disjoint[4096];

struct Lists {
    array<unsigned char,4096> mask{};
    // The array at a four-set records membership in the component.
    // At a five-set it records its current list of possible colors.
    vector<int> pending;

    Lists() {
        for (int a = 0; a <= ground; ++a)
            if (size_of(a) == 5) mask[a] = all;
    }

    void activate(int a) {
        assert(size_of(a) == 4);
        if (!mask[a]) {
            mask[a] = 1;
            pending.push_back(a);
        }
    }

    bool restrict_to(int h, int allowed) {
        assert(size_of(h) == 5);
        int next = mask[h] & allowed;
        if (!next) return false;
        if (next == mask[h]) return true;
        mask[h] = next;
        if (size_of(next) == 1) pending.push_back(h);
        for (int i = h; i; i -= low(i))
            if (mask[h-low(i)]) pending.push_back(h-low(i));
        return true;
    }

    bool prescribe(const Member& m) {
        activate(m[0]);
        for (int i = 1; i <= 4; ++i)
            for (int u = m[i]; u; u -= low(u))
                if (!restrict_to(m[0]+low(u), 1<<(i-1))) return false;
        return true;
    }

    bool inspect(int a) {
        int fixed[4]{}, possible[4]{};
        for (int u = ground-a; u; u -= low(u)) {
            int l = mask[a+low(u)];
            for (int t = l; t; t -= low(t)) possible[first(t)] |= low(u);
            if (size_of(l) == 1) fixed[first(l)] |= low(u);
        }
        for (int i = 0; i < 4; ++i) {
            int need = i < 2 ? 2 : 1;
            if (size_of(possible[i]) < need) return false;
            if (size_of(possible[i]) == need)
                for (int u = possible[i]; u; u -= low(u))
                    if (!restrict_to(a+low(u), 1<<i)) return false;
        }
        if (size_of(fixed[2]) >= 2 && size_of(fixed[3]) >= 2) return false;
        for (int i : {2,3}) {
            int j = 5-i;
            if (size_of(fixed[i]) >= 2 && fixed[j])
                for (int u = possible[j]-fixed[j]; u; u -= low(u))
                    if (!restrict_to(a+low(u), all^(1<<j))) return false;
        }
        // Opposites under all already forced transversals.
        for (int p = fixed[0]; p; p -= low(p))
        for (int q = fixed[1]; q; q -= low(q))
        for (int x = fixed[2]; x; x -= low(x))
        for (int y = fixed[3]; y; y -= low(y)) {
            int b = ground-a-low(p)-low(q)-low(x)-low(y);
            if (!prescribe({b,low(p),low(q),low(x),low(y)})) return false;
        }
        return true;
    }

    bool propagate() {
        for (size_t i = 0; i < pending.size(); ++i) {
            int a = pending[i];
            if (size_of(a) == 5) {
                assert(size_of(mask[a]) == 1);
                for (int h : disjoint[a])
                    if (!restrict_to(h, all^mask[a])) return false;
            } else if (!inspect(a)) return false;
        }
        pending.clear();
        return true;
    }

    // Keep a deletion only after a contradiction under that single choice.
    bool test_choices() {
        bool changed;
        do {
            changed = false;
            for (int a = 0; a <= ground; ++a) if (mask[a] && size_of(a) == 4)
                for (int u = ground-a; u; u -= low(u)) {
                    int h = a+low(u);
                    if (size_of(mask[h]) == 1) continue;
                    for (int t = mask[h]; t; t -= low(t)) {
                        if (!(mask[h] & low(t))) continue;
                        Lists test = *this;
                        if (test.restrict_to(h, low(t)) && test.propagate()) continue;
                        if (!restrict_to(h, all^low(t)) || !propagate()) return false;
                        changed = true;
                        if (size_of(mask[h]) == 1) break;
                    }
                }
        } while (changed);
        return true;
    }
};

int main() {
    for (int a = 0; a <= ground; ++a) if (size_of(a) == 5)
        for (int h = ground-a; h; h = (h-1)&(ground-a))
            if (size_of(h) == 5) disjoint[a].push_back(h);

    int pairs = 0, initial = 0, survivors = 0, branches = 0;
    for (int i : {1,2,4}) for (int j : {1,2,3}) {
        array<int,10> r{0,0,0,0,1,1,2,2,4,i}, s{0,0,0,0,1,1,2,2,3,j};
        sort(r.begin(),r.end());
        sort(s.begin(),s.end());
        do {
            bool sorted = true;
            for (int k = 1; k < 10; ++k)
                if (r[k-1] == r[k] && s[k-1] > s[k]) sorted = false;
            if (!sorted) continue;
            ++pairs;
            Member X{0,0,0,e,f}, Y = X;
            for (int k = 0; k < 10; ++k) {
                X[r[k]] += 1<<k;
                Y[s[k]] += 1<<k;
            }
            assert(X[0] == 15);
            Lists base;
            if (!base.prescribe(X) || !base.prescribe(Y) || !base.propagate()) continue;
            ++initial;
            if (!base.test_choices()) continue;
            ++survivors;
            for (int p = X[1]; p; p -= low(p))
            for (int q = X[2]; q; q -= low(q))
            for (int y = X[4]; y; y -= low(y)) {
                // e is the unique x choice at X. It retains color x at Z.
                int z = ground-X[0]-low(p)-low(q)-e-low(y);
                for (int word = 0; word < 256; ++word) {
                    Member Z{z,low(p),low(q),e,low(y)};
                    for (int k = 0; k < 4; ++k) Z[1+((word>>(2*k))&3)] += 1<<k;
                    if (size_of(Z[1]) < 2 || size_of(Z[2]) < 2 || Z[3] != e) continue;
                    ++branches;
                    Lists test = base;
                    assert(!test.prescribe(Z) || !test.propagate());
                }
            }
        } while (next_permutation(s.begin(),s.end()));
    }
    cout << pairs << " pairs, " << initial << " after propagation, "
         << survivors << " after testing colors, " << branches << " contradictions\n";
    assert(pairs == 2821 && initial == 76 && survivors == 8 && branches == 4800);
}
