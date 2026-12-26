// Integer verifier for Balanced-Neighborhood.md. Use C++17 with assertions.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif

using namespace std;
using Quad = array<int, 4>;
using Word = array<int, 16>;
constexpr int M = 2056;
constexpr int K = 792;
int weight(int x) { return __builtin_popcount(x); }

vector<Word> words;
bool compatible[M][M];
array<int, 384> image[M];
int first[M];
vector<int> minimizers[M];

void generate(Word &p, int n) {
    if (n == 16) {
        words.push_back(p);
        return;
    }
    for (int j = 0; j < 4; ++j) {
        bool ok = true;
        for (int k = 0; k < n; ++k) {
            if (j != p[k] && !((n ^ k) & ((1 << p[k]) | (1 << j)))) ok = false;
        }
        if (ok) {
            p[n] = j;
            generate(p, n + 1);
        }
    }
}

void build_symmetries() {
    Word w{};
    generate(w, 0);
    assert(words.size() == M);
    map<Word, int> index;
    for (int i = 0; i < M; ++i) index[words[i]] = i;
    for (int i = 0; i < M; ++i) for (int j = 0; j < M; ++j) {
        bool ok = true;
        for (int x = 0; x < 16; ++x)
            if (words[i][x] == words[j][15 - x]) ok = false;
        compatible[i][j] = ok;
    }

    Quad p{0, 1, 2, 3};
    int k = 0;
    do {
        for (int mask = 0; mask < 16; ++mask) {
            Word v;
            for (int i = 0; i < 16; ++i) {
                v[i] = mask;
                for (int r = 0; r < 4; ++r) v[i] ^= ((i >> p[r]) & 1) << r;
            }
            for (int a = 0; a < M; ++a) {
                for (int i = 0; i < 16; ++i) w[i] = p[words[a][v[i]]];
                image[a][k] = index.at(w);
            }
            ++k;
        }
    } while (next_permutation(p.begin(), p.end()));
    assert(k == 384);
    for (int a = 0; a < M; ++a) {
        first[a] = *min_element(image[a].begin(), image[a].end());
        for (int j = 0; j < k; ++j)
            if (image[a][j] == first[a]) minimizers[a].push_back(j);
    }
}

// Earlier tests ensure every word in the prefix has first[] >= p[0].
bool canonical(const Quad &p, int n) {
    for (int i = 0; i < n; ++i) if (first[p[i]] == p[0]) {
        for (int g : minimizers[p[i]]) {
            Quad a{};
            for (int j = 0; j < n; ++j) a[j] = image[p[j]][g];
            for (int j = 1; j < n; ++j)
                for (int u = j; u > 0 && a[u] < a[u-1]; --u) swap(a[u], a[u-1]);
            if (lexicographical_compare(a.begin(), a.begin()+n, p.begin(), p.begin()+n))
                return false;
        }
    }
    return true;
}

int number[4096], site[K], neighbor[16];
array<int, 21> adj[K];

void build_sites() {
    int k = 0;
    fill_n(number, 4096, -1);
    for (int x = 0; x < 4096; ++x) if (weight(x) == 5) {
        site[k] = x;
        number[x] = k++;
    }
    assert(k == K);
    for (int i = 0; i < K; ++i) {
        int d = 0;
        for (int j = 0; j < K; ++j) if (!(site[i] & site[j])) adj[i][d++] = j;
        assert(d == 21);
    }
    for (int v = 0; v < 16; ++v)
        for (int i = 0; i < 4; ++i) neighbor[v] |= 1 << (2*i + ((v >> i) & 1));
}

using Board = array<unsigned char, K>;
struct State {
    Board c;
    int queue[K], n = 0;
    Quad count{};

    void force(int i, int j) {
        assert(i >= 0 && (c[i] & (1 << j)));
        if (c[i] == (1 << j)) return;
        c[i] = 1 << j;
        queue[n++] = i;
    }

    void prepare(const Quad &p) {
        c.fill(15);
        for (int i = 0; i < 8; ++i) force(number[3840 | (1 << i)], i/2);
        for (int v = 0; v < 16; ++v) for (int j = 0; j < 4; ++j) {
            int u = 2*j + 1 - ((v >> j) & 1);
            force(number[neighbor[v] | (1 << u)], j);
            force(number[neighbor[v] | (256 << j)], words[p[j]][v]);
        }
    }

    bool propagate() {
        while (n) {
            int i = queue[--n], m = c[i];
            ++count[__builtin_ctz(m)];
            for (int j : adj[i]) if (c[j] & m) {
                c[j] ^= m;
                if (!c[j]) return false;
                if (!(c[j] & (c[j]-1))) queue[n++] = j;
            }
        }
        return true;
    }

    // An odd cycle of a common binary list rules out the whole branch.
    bool binary_bound(Quad &res) {
        res = count;
        Board seen{};
        for (int i = 0; i < K; ++i) if (weight(c[i]) == 2 && !seen[i]) {
            int sizes[3]{}, head = 0, end = 1, mask = c[i];
            queue[0] = i;
            seen[i] = 1;
            while (head < end) {
                int p = queue[head++], s = seen[p];
                ++sizes[s];
                for (int j : adj[p]) if (c[j] == mask) {
                    if (seen[j] == s) return true;
                    if (!seen[j]) {
                        seen[j] = 3-s;
                        queue[end++] = j;
                    }
                }
            }
            for (int a = 0; a < 4; ++a)
                if (mask >> a & 1) res[a] += min(sizes[1], sizes[2]);
        }
        return *min_element(res.begin(), res.end()) >= 90;
    }
};

int branches;
bool prove(State &s) {
    ++branches;
    if (!s.propagate() || *min_element(s.count.begin(), s.count.end()) >= 90)
        return true;
    Quad v;
    if (s.binary_bound(v)) return true;
    int bit = min_element(v.begin(), v.end()) - v.begin();
    int best = 0, x = -1;
    for (int i = 0; i < K; ++i) if (weight(s.c[i]) == 2 && (s.c[i] >> bit & 1)) {
        int score = 0;
        for (int j : adj[i]) score += s.c[i] == s.c[j] ? 8 : ((s.c[i] & s.c[j]) != 0);
        if (score > best) {
            x = i;
            best = score;
        }
    }
    if (x < 0) return false;
    for (int j = 0; j < 4; ++j) if (s.c[x] >> j & 1) {
        State t = s;
        t.force(x, j);
        if (!prove(t)) return false;
    }
    return true;
}

// For a constant quadruple of one word, permute the four interior
// points and flip exterior pairs in the unused coordinates of the word.
int orbit(int x, int word) {
    int y = x & 255;
    for (int j = 0; j < 4; ++j) {
        bool unused = true;
        for (int v = 0; v < 16; ++v)
            if (words[word][v] != words[word][v ^ (1 << j)]) unused = false;
        if (unused && ((y >> (2*j)) & 3) == 2) y -= 1 << (2*j);
    }
    return y | (((1 << weight(x >> 8)) - 1) << 8);
}

void prices(State &s, int word) {
    assert(s.propagate());
    int rep[K], size[4096]{}, mask[4096]{};
    for (int i = 0; i < K; ++i) {
        int x = rep[i] = orbit(site[i], word);
        assert(!size[x] || mask[x] == s.c[i]);
        ++size[x];
        mask[x] = s.c[i];
    }
    ifstream input("balanced_neighborhood.txt");
    assert(input);
    int key, c, x, y, j, w;
    array<Quad, 4096> fee[4]{};
    Quad total{};
    while (input >> key >> c >> x >> y >> j >> w) if (key == word) {
        assert(0 <= c && c < 4 && 0 <= j && j < 4 && 0 <= w && w <= 1000);
        bool exists = false;
        for (int i = 0; i < K; ++i) if (rep[i] == x)
            for (int b : adj[i]) if (rep[b] == y) exists = true;
        assert(exists && (mask[x] & mask[y] & (1 << j)));
        fee[c][x][j] += w;
        fee[c][y][j] += w;
        total[c] -= w;
    }
    assert(input.eof());
    cout << "word " << word << " bounds";
    for (int a = 0; a < 4; ++a) {
        for (int b = 0; b < 4096; ++b) if (size[b]) {
            int low = 100000;
            for (int h = 0; h < 4; ++h) if (mask[b] >> h & 1)
                low = min(low, fee[a][b][h] + (a == h ? size[b] : 0));
            total[a] += low;
        }
        assert(total[a] >= 90);
        cout << " " << total[a];
    }
    cout << "\n";
}

int prefixes[5], mixed, splits, priced;
void check(const Quad &p) {
    bool all_balanced = true;
    for (int i = 0; i < 16; ++i) {
        int mask = 0;
        for (int x : p) mask |= 1 << words[x][i];
        if (mask != 15) all_balanced = false;
    }
    if (all_balanced) return;
    ++mixed;
    State s;
    s.prepare(p);
    if ((p[0] == 3 || p[0] == 7) && p[0] == p[3]) {
        ++priced;
        prices(s, p[0]);
    } else {
        branches = 0;
        assert(prove(s));
        if (branches > 1) ++splits;
    }
}

void enumerate(Quad &p, int n, const vector<int> &available) {
    ++prefixes[n];
    if (n == 4) {
        check(p);
        return;
    }
    for (int a : available) {
        if (first[a] < (n ? p[0] : a)) continue;
        p[n] = a;
        if (!canonical(p, n+1)) continue;
        vector<int> rest;
        if (n < 3)
            for (int b : available) if (b >= a && compatible[a][b]) rest.push_back(b);
        enumerate(p, n+1, rest);
    }
}

int main() {
    build_symmetries();
    build_sites();
    vector<int> all;
    for (int a = 0; a < M; ++a) all.push_back(a);
    Quad p{};
    enumerate(p, 0, all);
    cout << "prefixes";
    for (int n : prefixes) cout << " " << n;
    cout << "\nmixed " << mixed << " branching " << splits << " prices " << priced << "\n";
}
