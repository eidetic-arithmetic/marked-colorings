// Rates at inactive rows for Singleton-Exteriors.md, adapted from tricolor_price.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <unordered_set>

using namespace std;
using U = unsigned;
int g[7][7];
int size_mask(int b) { return __builtin_popcount(U(b)); }

// Pick a canonical word for n <= 6. Sort by counts in the four colors,
// trying all ties, and permute all nonzero colors as well.
U canonical(int n) {
    assert(n <= 6);
    array<int,4> c{0,1,2,3};
    U result = ~0u;
    do {
        int degree[6] = {}, p[6] = {};
        for (int i=0; i<n; i++) {
            for (int j=0; j<n; j++)
                degree[i] += 1 << (3*c[g[i][j]]);
            int j = i;
            while (j && degree[p[j-1]] > degree[i]) {
                p[j] = p[j-1];
                j--;
            }
            p[j] = i;
        }
        int cut[7] = {}, k = 0;
        for (int i=1; i<n; i++)
            if (degree[p[i]] != degree[p[i-1]]) cut[++k] = i;
        cut[++k] = n;
        bool more;
        do {
            U code = 0;
            for (int i=0; i<n; i++) for (int j=0; j<i; j++)
                code = 4*code + c[g[p[i]][p[j]]];
            result = min(result, code);
            more = false;
            for (int h=0; h<k; h++)
                if (next_permutation(p+cut[h], p+cut[h+1])) {
                    more = true;
                    break;
                }
        } while (more);
    } while (next_permutation(c.begin()+1,c.end()));
    return result;
}

int count_rows[8], seen[8], minimum[8];
void score() {
    int color[7][4] = {}, labels[7] = {}, types[7] = {}, neighbors[7] = {};
    int r = 0, single[3] = {}, isolated = 0;
    for (int i=0; i<7; i++) {
        for (int j=0; j<7; j++) color[i][g[i][j]] |= 1<<j;
        neighbors[i] = 127 ^ color[i][0];
        for (int c=1; c<=3; c++)
            if (color[i][c]) labels[i] |= 1<<c;
        types[i] = size_mask(labels[i]);
        if (types[i] == 3) r++;
        if (types[i] == 1) single[__builtin_ctz(labels[i])-1]++;
        if (!types[i]) isolated++;
    }
    int h = 0;
    count_rows[r]++;
    for (int i=0; i<isolated; i++) (*min_element(single,single+3))++;
    int z = single[0]*single[1]+single[1]*single[2]+single[2]*single[0];
    int p = 0, w3 = 0;
    for (int i=0; i<7; i++) for (int j=0; j<i; j++) {
        int F = neighbors[i] & neighbors[j], ij = g[i][j];
        if (!ij && types[i]==2 && types[j]==2 && labels[i]!=labels[j]) p++;
        if (!neighbors[i] || !neighbors[j]) continue;
        // Count a possible flag on a blank pair with ordinary endpoints.
        // A fixed exclusive ordered pair must have a strict majority.
        if (!ij && types[i]!=3 && types[j]!=3) {
            for (int c=1; c<=3; c++) if ((labels[i] & ~labels[j]) >> c & 1)
                for (int d=1; d<=3; d++) if ((labels[j] & ~labels[i]) >> d & 1)
                    if (2*size_mask(color[i][c] & color[j][d]) > size_mask(F)) h++;
        }
        int different = F;
        for (int c=1; c<=3; c++) different ^= color[i][c] & color[j][c];
        // An ordinary endpoint distinguishes its two labels. For a tricolor
        // endpoint discard color a and distinguish the other two labels.
        bool ordinary = types[i]!=3 && types[j]!=3;
        for (int a=1; a<=(ordinary ? 1 : 3); a++) {
            int l = types[i]==3 ? 1+a%3 : __builtin_ctz(labels[i]);
            int k = types[j]==3 ? 1+a%3 : __builtin_ctz(labels[j]);
            int P = F;
            if (types[i]==3) P &= ~color[i][a];
            if (types[j]==3) P &= ~color[j][a];
            bool paid = !ordinary && ij==a;
            bool direct = ij && !paid;
            int ones = size_mask(P & (different ^ color[i][l] ^ color[j][k]))
                       + (direct && ((ij==l) != (ij==k)));
            int length = size_mask(P) + direct;
            w3 += (ordinary ? 3 : 1) * (min(ones, length-ones) + paid);
        }
    }
    int cost = 200*w3+204*(z-p)+240*h-600*r-75*r*(r-1)+675*r*isolated;
    assert(cost <= (r ? 6086 : 5352));

    // Count eligible centers. For a fixed order of their two labels,
    // collect candidates for the opposite-colored groups at the center.
    int clean = 0, centers = 0;
    for (int t=0; t<7; t++) if (types[t]==2) {
        int c=__builtin_ctz(labels[t]), d=__builtin_ctz(labels[t]^(1<<c));
        int a=color[t][d], b=color[t][c];
        if ((size_mask(a)==3 && size_mask(b)==3) ||
            (size_mask(a)==4 && size_mask(b)==2) ||
            (size_mask(a)==2 && size_mask(b)==4)) {
            // Singleton substitution. All edges between the two groups are blank.
            bool complete=true;
            for(int i=0;i<7;i++)
                if((a>>i&1) && (b & neighbors[i])) complete=false;
            if (complete) assert(cost<=3996);
        }
        // Nonsingleton substitution. Test the pattern first without,
        // then with, the two avoidance conditions.
        bool eligible=false;
        for (int i=0; i<7; i++) {
            if ((a>>i&1) && size_mask(b & color[i][0])>=3) eligible=true;
            if ((b>>i&1) && size_mask(a & color[i][0])>=3) eligible=true;
        }
        centers += eligible;
        for (int i=0; i<7; i++) {
            if ((labels[i]>>c)&1) a &= ~(1<<i);
            if ((labels[i]>>d)&1) b &= ~(1<<i);
        }
        bool good=false;
        for (int i=0; i<7; i++) {
            if ((a>>i&1) && size_mask(b & color[i][0])>=3) good=true;
            if ((b>>i&1) && size_mask(a & color[i][0])>=3) good=true;
        }
        clean += good;
    }
    for (int n=0; n<=min(5,centers); n++) {
        int slack=2*(6086-cost)-695*n-150*min(n,clean)-(r ? 0 : 810);
        assert(slack>=0);
        if (!seen[n]++ || slack<minimum[n]) minimum[n]=slack;
    }
}

void extend(int n, unordered_set<U>& out, int word, int deg[]) {
    int v = n-1, color[6] = {}, d = 0;
    for (int i=0; i<v; i++) {
        color[i] = (word >> (2*i)) & 3;
        d += !!color[i];
    }
    // The new vertex can always be chosen of least final degree.
    for (int i=0; i<v; i++) {
        if (d > deg[i] + !!color[i]) return;
        if (!color[i]) continue;
        for (int j=0; j<i; j++)
            if (color[j] && g[i][j] && color[i]!=color[j] &&
                color[i]!=g[i][j] && color[j]!=g[i][j]) return;
    }
    for (int i=0; i<v; i++) g[i][v] = g[v][i] = color[i];
    if (n==7) score();
    else out.insert(canonical(n));
}

int main() {
    unordered_set<U> prev{0};
    for (int n=2; n<=7; n++) {
        unordered_set<U> out;
        for (U q : prev) {
            int deg[7] = {};
            for (int i=n-2; i>=0; i--) for (int j=i-1; j>=0; j--) {
                g[i][j] = g[j][i] = q & 3;
                q >>= 2;
                deg[i] += !!g[i][j];
                deg[j] += !!g[i][j];
            }
            for (int a=0; a<1<<(2*(n-1)); a++) extend(n,out,a,deg);
        }
        if (n<7) cout << n << " vertices: " << out.size() << endl;
        prev.swap(out);
    }
    for (int r=0; r<8; r++) cout << "r " << r << " rows " << count_rows[r] << endl;
    for (int n=0; n<=5; n++) cout << "n " << n << " rows " << seen[n]
        << " minimum " << minimum[n] << endl;
}
