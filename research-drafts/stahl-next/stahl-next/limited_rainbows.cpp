// See Limited-Rainbows.md.  Build with assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;

constexpr int N = 792, all = (1<<12)-1;
using Four = array<int,4>;
using Word = array<int,16>;
constexpr Four balanced{2,2,2,2};
int weight(int v) { return __builtin_popcount(v); }
int index_of[4096], sites[N], neighbors[N][21], extensions[495][8];

void build_sites() {
    int n = 0, r = 0;
    fill_n(index_of, 4096, -1);
    for (int x=0; x<=all; ++x) if (weight(x)==5) {
        index_of[x] = n;
        sites[n++] = x;
    }
    assert(n==N);
    for (int i=0; i<N; ++i) {
        int z = 0;
        for (int j=0; j<N; ++j)
            if (!(sites[i]&sites[j])) neighbors[i][z++] = j;
        assert(z==21);
    }
    for (int x=0; x<=all; ++x) if (weight(x)==4) {
        int j = 0;
        for (int b=1; b<=all; b*=2)
            if (!(b&x)) extensions[r][j++] = index_of[x+b];
        assert(j==8);
        ++r;
    }
    assert(r==495);
}

// Keep one bit per allowed color.  Changes to singletons propagate
// immediately, including any further singletons they create.
struct Board {
    array<unsigned char,N> list{};
    Four used{};
    Board() { list.fill(15); }
    bool force(int i, int bit) {
        assert(0<=i && i<N && weight(bit)==1);
        if (!(list[i]&bit)) return false;
        if (list[i]==bit) return true;
        list[i] = bit;
        int stack[N], n = 1;
        stack[0] = i;
        while (n) {
            int x = stack[--n], a = list[x];
            ++used[__builtin_ctz(a)];
            for (int y: neighbors[x]) if (list[y]&a) {
                int w = (list[y] ^= a);
                if (!w) return false;
                if (weight(w)==1) stack[n++] = y;
            }
        }
        return true;
    }

    // Return false on an odd cycle among sites with a common binary list.
    bool count(Four &lower) const {
        lower = used;
        int seen[N]{}, queue[N];
        for (int x=0; x<N; ++x) if (!seen[x] && weight(list[x])==2) {
            int sides[3]{}, a = 0, b = 1;
            queue[0] = x;
            seen[x] = 1;
            while (a<b) {
                int i = queue[a++], s = seen[i];
                ++sides[s];
                for (int j: neighbors[i]) if (list[j]==list[i]) {
                    if (seen[j]==s) return false;
                    if (!seen[j]) {
                        seen[j] = 3-s;
                        queue[b++] = j;
                    }
                }
            }
            for (int j=0; j<4; ++j)
                if (list[x]>>j & 1) lower[j] += min(sides[1],sides[2]);
        }
        return true;
    }

    // Heuristic only.  Prefer a site in nearly complete rainbow stars.
    int branch(int color) const {
        int score[N]{}, best = -1, choice = -1;
        for (auto &e: extensions) {
            int mask = 0, n = 0;
            for (int i: e) if (weight(list[i])==1) {
                mask |= list[i];
                ++n;
            }
            if (mask==15) for (int i: e) score[i] += 2*n*n;
        }
        for (int i=0; i<N; ++i) if (weight(list[i])>1) {
            int a = score[i] + ((list[i]>>color & 1) ? 16 : 0);
            for (int j: neighbors[i]) if (weight(list[j])>1)
                a += list[i]==list[j] ? 4 : weight(list[i]&list[j]);
            a = a*8/weight(list[i]);
            if (a>best) { best=a; choice=i; }
        }
        assert(choice>=0);
        return choice;
    }
};

struct Test {
    Four profile;
    vector<int> parts[4], transversals, opposite;
    vector<Four> representatives;
    vector<Word> words;
    vector<vector<int>> group, minimizers;
    vector<int> least;
    Four selected{};
    long long prefixes[5]{}, rejected=0, split=0, calls=0, largest=0;

    explicit Test(Four p): profile(p) {}

    // Differing values i,j require differing representatives at i or j.
    void generate(int k, Word w) {
        if (k==int(representatives.size())) {
            words.push_back(w);
            return;
        }
        for (int i=0; i<4; ++i) {
            bool good = true;
            for (int j=0; j<k; ++j) if (w[j]!=i &&
                    representatives[j][i]==representatives[k][i] &&
                    representatives[j][w[j]]==representatives[k][w[j]]) {
                good = false;
                break;
            }
            if (good) {
                w[k] = i;
                generate(k+1,w);
            }
        }
    }

    // Permute the eight exterior points carrying parts to parts,
    // with the induced permutation of the colors.
    void symmetries() {
        map<Word,int> ids;
        for (int i=0; i<int(words.size()); ++i) ids[words[i]]=i;
        array<int,8> a{};
        iota(a.begin(),a.end(),0);
        int col[8];
        for (int i=0; i<4; ++i)
            for (int b: parts[i]) col[__builtin_ctz(b)-4]=i;
        do {
            Four p{-1,-1,-1,-1};
            bool good=true;
            for (int j=0; j<8; ++j) {
                int k=col[a[j]], old=col[j];
                if ((p[old]>=0 && p[old]!=k) || profile[old]!=profile[k]) {
                    good=false;
                    break;
                }
                p[old]=k;
            }
            if (!good) continue;
            int n=transversals.size(), perm[16];
            for (int j=0; j<n; ++j) {
                int image=0;
                for (int i=0; i<8; ++i)
                    if (transversals[j]>>(i+4)&1) image |= 16<<a[i];
                perm[j]=find(transversals.begin(),transversals.end(),image)
                        -transversals.begin();
                assert(perm[j]<n);
            }
            vector<int> g;
            for (auto &w: words) {
                Word z{};
                for (int j=0; j<n; ++j) z[perm[j]]=p[w[j]];
                g.push_back(ids.at(z));
            }
            group.push_back(move(g));
        } while (next_permutation(a.begin(),a.end()));
        minimizers.resize(words.size());
        for (int k=0; k<int(words.size()); ++k) {
            int m=k;
            for (auto &g: group) m=min(m,g[k]);
            least.push_back(m);
            for (int i=0; i<int(group.size()); ++i)
                if (group[i][k]==m) minimizers[k].push_back(i);
        }
    }

    bool canonical(int d) const {
        for (int h=0; h<d; ++h) if (least[selected[h]]==selected[0])
            for (int v: minimizers[selected[h]]) {
                Four t{};
                for (int u=0; u<d; ++u) t[u]=group[v][selected[u]];
                for (int i=1; i<d; ++i)
                    for (int j=i; j>0 && t[j]<t[j-1]; --j) swap(t[j],t[j-1]);
                if (lexicographical_compare(t.begin(),t.begin()+d,
                        selected.begin(),selected.begin()+d)) return false;
            }
        return true;
    }

    // On a known rainbow star the sorted counts can only increase.
    bool allowed(Four counts) const {
        sort(counts.rbegin(),counts.rend());
        return counts<=profile && counts!=balanced;
    }

    bool tighten(Board &s) const {
        bool again=true;
        while (again) {
            again=false;
            for (auto &e: extensions) {
                Four counts{};
                int seen=0;
                for (int i: e) if (weight(s.list[i])==1) {
                    ++counts[__builtin_ctz(s.list[i])];
                    seen |= s.list[i];
                }
                if (seen!=15) continue;
                if (!allowed(counts)) return false;
                for (int i: e) if (weight(s.list[i])>1) {
                    int mask=s.list[i];
                    for (int a=0; a<4; ++a) if (mask>>a & 1) {
                        Four test=counts;
                        ++test[a];
                        if (!allowed(test)) mask ^= 1<<a;
                    }
                    if (!mask) return false;
                    if (mask==s.list[i]) continue;
                    again=true;
                    if (weight(mask)==1) {
                        if (!s.force(i,mask)) return false;
                    } else s.list[i]=mask;
                }
            }
        }
        return true;
    }

    void prove(Board &s) {
        ++calls;
        if (!tighten(s)) return;
        Four lower{};
        if (!s.count(lower)) return;
        auto low=min_element(lower.begin(),lower.end());
        if (*low>=90) return;
        int x=s.branch(low-lower.begin());
        for (int a=1; a<=8; a*=2) if (s.list[x]&a) {
            Board child=s;
            if (child.force(x,a)) prove(child);
        }
    }

    void check(Board &s) {
        if (!tighten(s)) { ++rejected; return; }
        Four lower{};
        if (!s.count(lower) || *min_element(lower.begin(),lower.end())>=90) return;
        ++split;
        long long before=calls;
        prove(s);
        largest=max(largest,calls-before);
    }

    bool possible(const Board &s) const {
        for (int b: opposite) {
            Four t{1,1,1,1};
            for (int j=0; j<4; ++j) {
                int m=s.list[index_of[b|(1<<j)]];
                if (weight(m)==1) ++t[__builtin_ctz(m)];
            }
            if (!allowed(t)) return false;
        }
        return true;
    }

    void search(Board &s, int d, int start) {
        ++prefixes[d];
        if (d==4) { check(s); return; }
        for (int i=start; i<int(words.size()); ++i) {
            selected[d]=i;
            if (least[i]<selected[0]) continue;
            bool good=true;
            for (int v=0; v<int(opposite.size()); ++v) {
                Four t{1,1,1,1};
                for (int k=0; k<=d; ++k) ++t[words[selected[k]][v]];
                if (!allowed(t)) { good=false; break; }
            }
            if (!good || !canonical(d+1)) continue;
            Board next=s;
            for (int v=0; v<int(opposite.size()); ++v) {
                int site=index_of[opposite[v]|(1<<d)];
                if (!next.force(site,1<<words[i][v])) { good=false; break; }
            }
            if (good && possible(next)) search(next,d+1,i);
        }
    }

    void run() {
        Board s;
        int bit=16;
        for (int i=0; i<4; ++i) for (int j=0; j<profile[i]; ++j) {
            parts[i].push_back(bit);
            assert(s.force(index_of[15|bit],1<<i));
            bit*=2;
        }
        for (int a: parts[0]) for (int b: parts[1])
            for (int c: parts[2]) for (int d: parts[3]) {
                representatives.push_back({a,b,c,d});
                transversals.push_back(a+b+c+d);
                opposite.push_back(all-15-a-b-c-d);
            }
        generate(0,{});
        symmetries();
        search(s,0,0);
        for (int i: profile) cout << i;
        cout << " words " << words.size() << " symmetries " << group.size()
             << " prefixes";
        for (auto n: prefixes) cout << ' ' << n;
        cout << " rejected " << rejected << " split " << split
             << " calls " << calls << " largest " << largest << endl;
    }
};

#ifndef LIMITED_RAINBOWS_LIBRARY
int main() {
    build_sites();
    Test({3,2,2,1}).run();
    Test({3,3,1,1}).run();
}
#endif
