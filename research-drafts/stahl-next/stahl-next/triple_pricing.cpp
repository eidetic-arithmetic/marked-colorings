// See Triple-Pricing.md. Build with assertions enabled.
#define MINIMUM_PROFILE_LIBRARY
#include "minimum_profile.cpp"

constexpr int cap = 1006;
using PairTable = array<array<unsigned char,cap>,cap>;

struct Triple : Wide {
    Triple() : Wide({3,3,1,1}) {}
    PairTable pair{};
    vector<Four> indicator;
    Board start;
    long long seen[5]{}, checks[5]{}, retained[5]{};
    Pool adjacent[cap][4];

    void setup() {
        int bit = 16;
        for (int i=0; i<4; ++i) for (int j=0; j<profile[i]; ++j) {
            parts[i].push_back(bit);
            assert(start.force(index_of[15|bit],1<<i));
            bit *= 2;
        }
        for (int a: parts[0]) for (int b: parts[1]) {
            int c = parts[2][0], d = parts[3][0];
            representatives.push_back({a,b,c,d});
            transversals.push_back(a+b+c+d);
            opposite.push_back(all-15-a-b-c-d);
        }
        generate(0,{});
        symmetries();
        assert(words.size()==cap && opposite.size()==9);
        // Images of constant words recover each color permutation.
        Four first{};
        for (int i=0; i<4; ++i) {
            Word w{};
            fill_n(w.begin(),9,i);
            first[i]=find(words.begin(),words.end(),w)-words.begin();
            assert(first[i]<cap);
        }
        for (auto &g: group) {
            Four p{};
            for (int i=0; i<4; ++i) p[i]=words[g[first[i]]][0];
            indicator.push_back(p);
        }
        tables();
    }

    // Four bits per count. Each star has only eight extensions.
    // An invalid partial profile has entry -1. Otherwise record
    // all colors that remain possible on an unresolved site.
    int lookup[65536], unit[16]{};
    void tables() {
        for (int j=0; j<4; ++j) unit[1<<j] = 1<<(4*j);
        for (int z=0; z<65536; ++z) {
            Four f{};
            int n = 0;
            for (int j=0; j<4; ++j) {
                f[j] = (z>>(4*j))&15;
                n += f[j];
            }
            lookup[z] = fits(f) ? 15 : -1;
            if (n<8 && lookup[z]>0) for (int j=0; j<4; ++j) {
                ++f[j];
                if (!fits(f)) lookup[z] ^= 1<<j;
                --f[j];
            }
        }
    }

    bool scan_all(Board &s) const {
        bool change = true;
        while (change) {
            change = false;
            for (auto &e: extensions) {
                int z = 0;
                for (int i: e) z += unit[s.list[i]];
                int mask = lookup[z];
                if (mask<0) return false;
                if (mask==15) continue;
                for (int i: e) if ((s.list[i]&~mask) && weight(s.list[i])>1) {
                    int m = s.list[i]&mask;
                    if (!m) return false;
                    if (weight(m)==1) {
                        if (!s.force(i,m)) return false;
                    } else s.list[i] = m;
                    change = true;
                }
            }
        }
        return true;
    }

    bool place(Board &s, int d, int i) const {
        for (int v=0; v<9; ++v)
            if (!s.force(index_of[opposite[v]|(1<<d)],1<<words[i][v])) return false;
        return true;
    }

    int price(Board &s, int want, int d) {
        ++seen[d];
        if (!scan_all(s)) return 0;
        Four l{};
        if (!s.count(l)) return 0;
        for (int j=0; j<4; ++j) if (l[j]>=90) want &= ~(1<<j);
        if (!want) return 0;
        // When only colors 0 and 1 occur in the placed words, colors
        // 2 and 3 can be swapped along with their singleton points.
        bool symmetric = true;
        for (int k=0; k<d; ++k)
            for (int v=0; v<9; ++v)
                if (words[selected[k]][v]>=2) symmetric=false;
        ++checks[d];
        auto p=make_unique<Price>(s);
        for (int j=0; j<4; ++j) if ((want>>j)&1) {
            if (p->score(j,d==2 ? 96 : 128)>0) {
                want ^= 1<<j;
                if (symmetric && j==2) want &= ~8;
            } else if (symmetric && j==2) break;
        }
        if (want) ++retained[d];
        return want;
    }

    // Bit c in pair[i][j] retains c as a possible deficient color.
    // Every actual deficiency must survive on every two rows.
    void pairs() {
        for (int i=0; i<cap; ++i) if (least[i]==i) {
            selected[0]=i;
            Board a=start;
            if (!place(a,0,i)) continue;
            for (int j=i; j<cap; ++j) {
                selected[1]=j;
                if (least[j]<i || !canonical(2)) continue;
                Board s=a;
                if (!place(s,1,j)) continue;
                int m=price(s,15,2);
                if (!m) continue;
                for (int k=0; k<int(group.size()); ++k) {
                    int x=group[k][i], y=group[k][j], t=0;
                    for (int c=0; c<4; ++c) if (m>>c & 1) t |= 1<<indicator[k][c];
                    pair[x][y] |= t;
                    pair[y][x] |= t;
                }
            }
        }
        // Search order only. Recompute the symmetries in the new order.
        int order[cap], total[cap]{};
        iota(order,order+cap,0);
        for (int i=0; i<cap; ++i) for (int j=0; j<cap; ++j)
            total[i] += weight(pair[i][j]);
        stable_sort(order,order+cap,[&](int i,int j){return total[i]<total[j];});
        auto tmp=make_unique<PairTable>(pair);
        auto old=words;
        for (int i=0; i<cap; ++i) {
            words[i]=old[order[i]];
            for (int j=0; j<cap; ++j) {
                pair[i][j]=(*tmp)[order[i]][order[j]];
                for (int c=0; c<4; ++c)
                    if (pair[i][j]>>c & 1) adjacent[i][c].set(j);
            }
        }
        group.clear();
        minimizers.clear();
        least.clear();
        symmetries();
    }

    void go(const Board &s, int d, int want, int lo) {
        for (int i=lo; i<cap; ++i) {
            int m=want;
            for (int k=0; k<d; ++k) m &= pair[selected[k]][i];
            if (!m) continue;
            selected[d]=i;
            if (least[i]<selected[0] || !canonical(d+1)) continue;
            // A sorted triple needs a fourth word of index at least i,
            // compatible with all three rows at the same color.
            if (d==2) for (int c=0; c<4; ++c) if (m>>c & 1) {
                Pool p=adjacent[selected[0]][c]&adjacent[selected[1]][c]&adjacent[i][c];
                if (!p[i] && p._Find_next(i)>=cap) m ^= 1<<c;
            }
            if (!m) continue;
            Board child=s;
            if (!place(child,d,i)) continue;
            ++prefixes[d+1];
            if (d==2) m=price(child,m,3);
            if (!m) continue;
            if (d==3) {
                if (!scan_all(child)) continue;
                long long old=calls;
                finish(child,m,0);
                largest=max(largest,calls-old);
            } else go(child,d+1,m,i);
        }
    }

    void run() {
        setup();
        pairs();
        go(start,0,15,0);
        for (int d=2; d<=3; ++d)
            cout << "length " << d << " tested " << seen[d] << " priced " << checks[d]
                 << " retained " << retained[d] << endl;
        cout << "prefixes";
        for (int j=1; j<=4; ++j) cout << " " << prefixes[j];
        cout << " calls " << calls << " largest " << largest << " depth " << deep << endl;
    }
};

int main() {
    build_sites();
    Wide::setup_fours();
    make_unique<Triple>()->run();
}
