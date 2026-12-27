// Exhaust the inactive seven-vertex rows having tricolored incident labels.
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

int count_rows[8], max_price[8][3];
#ifdef FLAG_ROWS
int flag_price[8][4], distance_price[8][5];
#endif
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
#ifdef FLAG_ROWS
    int h = 0;
#else
    if (!r) return;
#endif
    count_rows[r]++;
    for (int i=0; i<isolated; i++) (*min_element(single,single+3))++;
    int z = single[0]*single[1]+single[1]*single[2]+single[2]*single[0];
    int p = 0, w3 = 0;
    for (int i=0; i<7; i++) for (int j=0; j<i; j++) {
        int F = neighbors[i] & neighbors[j], ij = g[i][j];
        if (!ij && types[i]==2 && types[j]==2 && labels[i]!=labels[j]) p++;
        if (!neighbors[i] || !neighbors[j]) continue;
#ifdef FLAG_ROWS
        // Count a possible flag on a blank pair with ordinary endpoints.
        // A fixed exclusive ordered pair must have a strict majority.
        if (!ij && types[i]!=3 && types[j]!=3) {
            for (int c=1; c<=3; c++) if ((labels[i] & ~labels[j]) >> c & 1)
                for (int d=1; d<=3; d++) if ((labels[j] & ~labels[i]) >> d & 1)
                    if (2*size_mask(color[i][c] & color[j][d]) > size_mask(F)) h++;
        }
#endif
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
#ifdef FLAG_ROWS
    flag_price[r][0] = max(flag_price[r][0], 100*w3+87*(z-p)+150*h);
    flag_price[r][1] = max(flag_price[r][1], 10*w3+9*(z-p)+12*h);
    flag_price[r][2] = max(flag_price[r][2], 5*w3+6*(z-p)+5*h);
    flag_price[r][3] = max(flag_price[r][3], 2*w3+3*(z-p)+3*h);
    // Lose one apex per pair at distance five. The third row is doubled
    // to clear the half from counting both ends of a conflict.
    int twice = r*(2-isolated);
    int d0 = 100*w3+87*(z-p)+150*h-210*twice;
    int d1 = 10*w3+9*(z-p)+12*h-18*twice;
    int d2 = 10*w3+12*(z-p)+10*h-25*twice;
    // The last two rows include internal edges. Each deleted vertex
    // has at most five neighbors in the original antipode-free set.
    int d3 = 200*w3+204*(z-p)+240*h-600*r-75*r*(r-1)+675*r*isolated;
    int d4 = 40*w3+40*(z-p)+51*h-120*r-18*r*(r-1)+150*r*isolated;
    int values[] = {d0,d1,d2,d3,d4};
    for (int j=0; j<5; j++)
        if (count_rows[r]==1 || values[j]>distance_price[r][j])
            distance_price[r][j] = values[j];
#endif
    max_price[r][0] = max(max_price[r][0], w3);
    max_price[r][1] = max(max_price[r][1], 17*w3+24*(z-p));
    max_price[r][2] = max(max_price[r][2], 5*w3+9*(z-p));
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
#ifdef FLAG_ROWS
    for (int r=0; r<=7; r++)
        cout << r << " " << count_rows[r] << " " << flag_price[r][0]
             << " " << flag_price[r][1] << " " << flag_price[r][2]
             << " " << flag_price[r][3] << " " << distance_price[r][0]
             << " " << distance_price[r][1] << " " << distance_price[r][2]
             << " " << distance_price[r][3] << " " << distance_price[r][4] << endl;
#else
    for (int r=1; r<=7; r++)
        cout << r << " " << count_rows[r] << " " << max_price[r][0]
             << " " << max_price[r][1] << " " << max_price[r][2] << endl;
#endif
}
