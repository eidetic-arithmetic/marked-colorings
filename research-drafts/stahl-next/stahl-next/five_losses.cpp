// The two sign tables in five-losses.md. All transforms use integers.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;

using Vec = array<int,6>;
using Table = array<int,32>;
constexpr int words = 1<<16;
int vertex[2][16];   // antipodal representatives on the two parity halves
Vec linear[2][words];  // 16 times the conditional linear coefficient vector

int sign(int mask, int bit) { return mask>>bit & 1 ? -1 : 1; }

int dot(const Vec &a, const Vec &b) {
    int d = 0;
    for (int i = 0; i < 6; ++i) d += a[i]*b[i];
    return d;
}

void init() {
    for (int x = 0; x < 32; ++x) vertex[__builtin_parity(x)][x/2] = x;
    for (int e : {0,1}) for (int f = 0; f < words; ++f)
        for (int j = 0; j < 16; ++j) for (int i = 0; i < 6; ++i)
            linear[e][f][i] += sign(f,j)*sign(vertex[e][j],i);
}

// Normalize just the function on the even half. Permuting the six
// coordinates or changing an even number of their signs preserves it
// as a domain and acts by a bijection on odd-half assignments.
vector<int> representatives() {
    vector<bool> seen(words);
    vector<int> out;
    for (int f = 0; f < words; ++f) if (!seen[f]) {
        out.push_back(f);
        Vec p{0,1,2,3,4,5};
        do {
            for (int mask = 0; mask < 64; ++mask) if (!__builtin_parity(mask)) {
                int g = 0;
                for (int j = 0; j < 16; ++j) {
                    int y = mask;
                    for (int i = 0; i < 6; ++i)
                        if (vertex[0][j]>>i & 1) y ^= 1<<p[i];
                    // On replacing y by its antipode also flip the value.
                    int flip = y>>5;
                    if (flip) y ^= 63;
                    g |= (((f>>j & 1)^flip) << (y/2));
                }
                seen[g] = true;
            }
        } while (next_permutation(p.begin(), p.end()));
    }
    assert(count(seen.begin(), seen.end(), true) == words);
    return out;
}

// q represents 64 Qf. Check the signed profiles, including the zeros.
bool first(const Table &q) {
    for (int y = 0; y < 32; ++y) if (abs(q[y]) == 100) {
        const int profile[] = {100,-40,12,0,-12,40,-100};
        int s = q[y]/100;
        for (int x = 0; x < 32; ++x)
            if (q[x] != s*profile[__builtin_popcount(x^y)]) return false;
        return true;
    }
    return false;
}

bool second(const Table &q) {
    for (int i = 0; i < 6; ++i) {
        int mask = 63^(1<<i);
        int s = q[0] < 0 ? -1 : 1;
        int low = -1;
        for (int x = 0; x < 32; ++x) if (abs(q[x]) == 20) low = x;
        if (low == -1) continue;
        bool ok = true;
        const int profile[] = {20,52,68,68,52,20};
        for (int x = 0; x < 32; ++x) {
            int d = __builtin_popcount((x^low)&mask);
            int value = (__builtin_parity(x&mask) ? -s : s)*profile[d];
            if (q[x] != value) ok = false;
        }
        if (ok) return true;
    }
    return false;
}

// Every edge in direction i has an even endpoint. Test one per
// antipodal pair, using the same representative rule as above.
bool independent(int f, int g, int i) {
    for (int j = 0; j < 16; ++j) {
        int y = vertex[0][j]^(1<<i);
        int flip = y>>5;
        if (flip) y ^= 63;
        if (sign(f,j) != sign(g,y/2)*(flip ? -1 : 1)) return false;
    }
    return true;
}

int main() {
    init();
    auto reps = representatives();
    cout << reps.size() << " even representatives" << endl;
    int cases = 0, count_first = 0, count_second = 0;
    map<array<int,3>,int> small;
    for (int f : reps) for (int g = 0; g < words; ++g) {
        const Vec &a = linear[0][f], &b = linear[1][g];
        // One coordinate sign change interchanges the two halves.
        if (dot(a,a) < dot(b,b)) continue;
        ++cases;
        int cost = 4096-16*dot(a,b); // 2048 C(f)
        assert(cost >= 0 && cost%256 == 0);
        if (cost == 0) {
            assert(a == b && dot(a,a) == 256);
            assert(count(a.begin(), a.end(), 0) == 5);
            continue;
        }
        for (int i = 0; i < 6; ++i) {
            int t = abs(a[i]-b[i]); // 32 times the degree-five coefficient
            int gap = cost-160*t;
            assert(t%2 == 0 && gap%64 == 0);
            if (gap <= 256) {
                if (gap <= 128 || gap == 256)
                    assert(independent(f,g,i));
                ++small[{cost/256,t/2,gap/64}];
            }
        }

        Table q{};
        int norm = 0;
        for (int x = 0; x < 32; ++x) {
            int e = __builtin_parity(x);
            int u = 32*sign(e ? g : f,x/2);
            for (int i = 0; i < 6; ++i)
                u += sign(x,i)*(-a[i]-b[i]+(e ? -4 : 4)*(a[i]-b[i]));
            q[x] = u;
            norm += abs(u);
        }
        if (norm < cost) continue;
        if (cost == 512 && norm == 520 && first(q)) ++count_first;
        else {
            assert(cost == 1792 && norm == 1920 && second(q));
            ++count_second;
        }
    }
    cout << cases << " signs, profiles " << count_first << ' ' << count_second << endl;
    for (auto [row,n] : small)
        cout << row[0] << ' ' << row[1] << ' ' << row[2] << " count " << n << endl;
}
