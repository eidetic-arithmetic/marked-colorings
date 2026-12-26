// A twelvefold cover needs 52 sites. Run with assertions enabled.
#include <algorithm>
#include <cassert>
#include <iostream>
#ifdef NDEBUG
#error Enable assertions for this check
#endif

constexpr int n = 12, L = 51;
int d[n], left[n], w[n][n], t[n][n], c[n][n];
int lists, tables, best = -10000;

int mod4(int x) { return (x % 4 + 4) % 4; }

// When rows i,j are complete the least residues for the second
// edge are known. A residual degree must fit on the other vertices.
bool rows(int i, int j) {
    int slack = 10*t[i][j] - 9*105;
    if (slack >= 27) return true; // skip this test
    int u[n], largest = 0, sum = 0;
    for (int k=0; k<n; ++k) if (k!=i && k!=j)
        u[k] = d[i]+d[j]-2*c[i][j]+2*d[k]+c[i][k]+c[j][k];
    for (int k=0; k<n; ++k) if (k!=i && k!=j) {
        int r = slack;
        for (int l=0; l<n; ++l) if (l!=i && l!=j && l!=k)
            r -= mod4(u[k]+u[l]-105);
        if (r < 0) return false;
        assert(r % 4 == 0);
        largest = std::max(largest, r);
        sum += r;
    }
    return sum % 8 == 0 && 2*largest <= sum;
}

// B_ij,kl - T_ij - T_kl is common to all three splittings.
int minimum(int i, int j, int k, int l) {
    int residue = c[i][j]+c[i][k]+c[i][l]+c[j][k]+c[j][l]+c[k][l]-2*L;
    int low = 105 - std::min({t[i][j]+t[k][l], t[i][k]+t[j][l], t[i][l]+t[j][k]});
    return low + mod4(residue-low);
}

void triples() {
    ++tables;
    int least = 10000;
    for (int i=0; i<n; ++i) for (int j=0; j<i; ++j) for (int k=0; k<j; ++k) {
        int r = t[i][j]+t[i][k]+t[j][k]-21*L;
        for (int l=0; l<n; ++l) if (l!=i && l!=j && l!=k)
            r -= minimum(i,j,k,l);
        least = std::min(least, r);
    }
    assert(least < 0);
    best = std::max(best, least);
}

// Enumerate the excess over the least T entries, in units of five.
void fill(int i, int j) {
    if (i == n) {
        triples();
        return;
    }
    if (j == n) {
        if (left[i]) return;
        for (int k=0; k<i; ++k) if (!rows(k,i)) return;
        fill(i+1,i+2);
        return;
    }
    int limit = std::min(left[i],left[j]);
    if (j > i+1 && d[j] == d[j-1]) {
        bool interchangeable = true;
        for (int k=0; k<i; ++k) if (w[k][j] != w[k][j-1])
            interchangeable = false;
        if (interchangeable) limit = std::min(limit,w[i][j-1]);
    }
    for (int a=0; a<=limit; ++a) {
        w[i][j] = w[j][i] = a;
        left[i] -= a;
        left[j] -= a;
        t[i][j] += 5*a;
        t[j][i] += 5*a;
        c[i][j] = c[j][i] = (L+2*(d[i]+d[j])-t[i][j])/5;
        fill(i,j+1);
        left[i] += a;
        left[j] += a;
        t[i][j] -= 5*a;
        t[j][i] -= 5*a;
    }
}

void degrees(int i, int sum) {
    if (i < n) {
        for (int a=i ? d[i-1] : 0; a<10; ++a) {
            d[i] = a;
            degrees(i+1, sum+a);
        }
        return;
    }
    if ((sum-5*L) % 10) return;
    for (int k=0; k<n; ++k) {
        int r = 21*L;
        for (int l=0; l<n; ++l) if (l!=k) {
            t[k][l] = 96+(L+2*(d[k]+d[l])-96+100)%5;
            r -= t[k][l];
        }
        if (r < 0 || r % 5) return;
        left[k] = r/5;
    }
    ++lists;
    fill(0,1);
}

int main() {
    degrees(0,0);
    std::cout << lists << " degree lists, " << tables << " tables, "
              << best << " best minimum triple slack\n";
    assert(lists == 114 && tables == 22 && best == -4);
}
