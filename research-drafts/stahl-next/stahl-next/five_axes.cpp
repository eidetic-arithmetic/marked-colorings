// A five-cube modulo opposition, represented by its even vertices.
// See Five-Axes.md. Compile as GNU C++17 with assertions.
#define CUBE_LIBRARY_90
#include "cube_extension.cpp"
#include <string>
using namespace std;
int tax[8][8], q[32], links[5], order5[10], score5[32], root5;
bool blank5;
long long count5[6][21], tried5[21], pass5[21];
long long nodes5;
int calls5;
bool pending5;
vector<string> unproved5;

// Stop the first packing attempt at an unproved node or after 75 calls.
// The entire original assignment then remains on the list for further tests.
void check(int c, const Block *cache) {
    if (pending5) return;
    ++nodes5;
    if (++calls5 > 75 || !test_order(c, cache)) pending5 = true;
}

// First minimize the cost incident to the root, then the sorted neighbor
// labels, then the ten pair labels in their chosen order.
bool normal5() {
    for (int v = 0; v < 32; v++)
        if (!(__builtin_popcount(v) & 1)) {
            if (blank5 && v) continue;
            if (!blank5 && score5[v] < root5) return false;
            if (score5[v] != root5) continue;
            for (int sign : {1, -1})
                for (int b = 0; b < (blank5 ? 3 : 1); ++b) {
                    auto change = [&](int x) {
                        return (6 + 2 * b + sign * (q[x] - (blank5 ? 0 : q[v]))) % 6;
                    };
                    array<int, 5> ids{0, 1, 2, 3, 4}, nbr{};
                    for (int i = 0; i < 5; i++) nbr[i] = change(v ^ links[i]);
                    auto a = nbr;
                    sort(a.begin(), a.end());
                    bool tie = true;
                    for (int i = 0; i < 5; i++) {
                        if (a[i] < q[links[i]]) return false;
                        if (a[i] > q[links[i]]) {
                            tie = false;
                            break;
                        }
                    }
                    if (!tie) continue;
                    do {
                        bool ok = true;
                        for (int i = 0; i < 5; i++)
                            if (nbr[ids[i]] != a[i]) {
                                ok = false;
                                break;
                            }
                        if (!ok) continue;
                        for (int p : order5) {
                            int u = v;
                            for (int i = 0; i < 5; i++)
                                if (p >> i & 1) u ^= 1 << ids[i];
                            int w = change(u);
                            if (w < q[p]) return false;
                            if (w > q[p]) break;
                        }
                    } while (next_permutation(ids.begin(), ids.end()));
                }
        }
    return true;
}

void record5(int c) {
    int m = 2 * c + blank5;
    assert(m >= 10 && m <= 20);
    ++tried5[m];
    if (!normal5()) return;
    for (int i = 0; i < 32; i++)
        if (__builtin_popcount(i) & 1) q[i] = q[31 - i] < 6 ? (q[31 - i] + 3) % 6 : 7;
    int d = 0;
    for (int i = 0; i < 5; ++i) {
        bool active = false;
        for (int j = 0; j < 32; ++j) active |= q[j] != q[j ^ (1 << i)];
        d += active;
    }
    assert(d >= 2);
    ++count5[d][m];
    if (d != 5) return;
    for (int i = 0; i < 64; i++) label[i] = q[i % 32];
    int actual = 0;
    for (const Edge &e : edges) actual += !(palette[label[e.x]] & palette[label[e.y]]);
    assert(actual == m);
    assert(confirmed.none() && deleted.none());
    pending5 = false;
    calls5 = 0;
    check(m);
    assert(confirmed.none() && deleted.none());
    if (pending5) {
        ++pass5[m];
        string word;
        for (int x : q) word += char('0' + x);
        unproved5.push_back(word);
    }
}
// Each pair vertex sees its two named neighbors and three disjoint pairs.
// Only the earlier vertices of this list can already have been assigned.
int adj5[10][5], cnt5[10];
void fill5(int k, int c) {
    const int cap = 10 - blank5;
    if (k == 10) {
        record5(c);
        return;
    }
    int a[10][6]{}, m[10]{}, s = c;
    for (int l = k; l < 10; l++) {
        m[l] = 20;
        for (int j = 0; j < 6; j++) {
            for (int i = 0; i < cnt5[l]; i++) {
                int p = adj5[l][i];
                if (q[p] != -1) a[l][j] += tax[j][q[p]];
            }
            m[l] = min(m[l], a[l][j]);
        }
        s += m[l];
        if (s > cap) return;
    }
    int v = order5[k];
    for (int j = 0; j < 6; j++)
        if (s - m[k] + a[k][j] <= cap) {
            q[v] = j;
            score5[v] = a[k][j];
            for (int i = 0; i < cnt5[k]; ++i) score5[adj5[k][i]] += tax[j][q[adj5[k][i]]];
            fill5(k + 1, c + a[k][j]);
            for (int i = 0; i < cnt5[k]; ++i) score5[adj5[k][i]] -= tax[j][q[adj5[k][i]]];
            q[v] = -1;
        }
}
void seed5(int k, int c, int x) {
    if (k == 5) {
        root5 = score5[0] = c;
        for (int p : order5) q[p] = -1;
        fill5(0, c);
        return;
    }
    for (int j = x; j < 6; ++j)
        if (blank5 || c + tax[q[0]][j] <= 1) {
            q[links[k]] = j;
            score5[links[k]] = tax[q[0]][j];
            seed5(k + 1, c + tax[q[0]][j], j);
        }
}
int main(int argc, char **argv) {
    assert(argc == 1 || argc == 2);
    setup();
    setup_balance();
    read_prices("cube_prices.txt");
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++) {
            int r = palette[i] & palette[j];
            tax[i][j] = (r == palette[i]) + (r == palette[j]);
        }
    int l = 0;
    for (int i = 0; i < 5; i++) {
        links[i] = 31 ^ (1 << i);
        for (int j = i + 1; j < 5; j++) order5[l++] = (1 << i) | (1 << j);
    }
    for (int i = 0; i < 10; i++) {
        for (int p : links)
            if (__builtin_popcount(p ^ order5[i]) == 4) adj5[i][cnt5[i]++] = p;
        for (int j = 0; j < i; j++)
            if (!(order5[i] & order5[j])) adj5[i][cnt5[i]++] = order5[j];
        assert(cnt5[i] >= 2 && cnt5[i] <= 5);
    }
    for (bool z : {false, true}) {
        blank5 = z;
        q[0] = z ? 6 : 0;
        seed5(0, 0, 0);
    }
    cerr << "Charge  Trials  Two  Three  Four  Five  Remaining\n";
    for (int m = 10; m <= 20; m++)
        if (tried5[m]) {
            cerr << m << " " << tried5[m];
            for (int d = 2; d <= 5; d++) cerr << " " << count5[d][m];
            cerr << " " << pass5[m] << endl;
        }
    cerr << "Packing calls " << nodes5 << endl;
    assert(nodes5 == 63617 && unproved5.size() == 892);
    prices.clear();
    if (argc == 2) read_prices(argv[1]);
    int left = 0;
    for (const auto &word : unproved5) {
        for (int j = 0; j < 64; ++j) label[j] = word[j % 32] - '0';
        if (any_of(prices.begin(), prices.end(), [](const Prices &p) { return p.reject(On{}); }))
            continue;
        cout << word << '\n';
        ++left;
    }
    cerr << "Prices " << prices.size() << " remaining " << left << endl;
    if (argc == 2) assert(left == 23);
}
