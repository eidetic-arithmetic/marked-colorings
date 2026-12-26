// See Isolated-4211.md.
#define LIMITED_RAINBOWS_LIBRARY
#include "limited_rainbows.cpp"

struct Isolated : Test {
    int examined = 0, exceptions = 0;
    Isolated() : Test({4,2,1,1}) {}

    // Coordinatewise extension to either allowed profile.
    bool fits(Four f) const {
        sort(f.rbegin(),f.rend());
        return !f[3] || (f[1]<=2 && f[2]<=1);
    }

    // Intersect a site's list with a mask.  Propagate new singletons.
    bool keep(Board &s, int i, int mask, bool &change) const {
        int m = s.list[i]&mask;
        if (!m) return false;
        if (m==s.list[i]) return true;
        change = true;
        if (weight(m)==1) return s.force(i,m);
        s.list[i] = m;
        return true;
    }

    // At profile 4211 all four interior words agree.
    bool agree(Board &s, const int (&e)[8], bool &change) const {
        int z = sites[e[0]]&sites[e[1]], options[4][4], n[4]{};
        for (int i: e) {
            int j = __builtin_ctz(s.list[i]);
            options[j][n[j]++] = sites[i]-z;
        }
        for (int a=0; a<n[0]; ++a) for (int b=0; b<n[1]; ++b)
        for (int c=0; c<n[2]; ++c) for (int d=0; d<n[3]; ++d) {
            int y = all-z-options[0][a]-options[1][b]-options[2][c]-options[3][d];
            int m = 15;
            for (int t=z; t; t&=t-1) m &= s.list[index_of[y+(t&-t)]];
            for (int t=z; t; t&=t-1)
                if (!keep(s,index_of[y+(t&-t)],m,change)) return false;
        }
        return true;
    }

    bool propagate(Board &s) const {
        bool change = true;
        while (change) {
            change = false;
            for (auto &e: extensions) {
                Four f{};
                int seen = 0, known = 0;
                for (int i: e) if (weight(s.list[i])==1) {
                    ++f[__builtin_ctz(s.list[i])];
                    seen |= s.list[i];
                    ++known;
                }
                if (weight(seen)<3) continue;
                if (!fits(f)) return false;
                if (known==8) {
                    if (seen==15 && *max_element(f.begin(),f.end())==4 &&
                            !agree(s,e,change)) return false;
                    continue;
                }
                int m = 0;
                for (int j=0; j<4; ++j) {
                    Four g = f;
                    ++g[j];
                    if (fits(g)) m |= 1<<j;
                }
                for (int i: e) if (weight(s.list[i])>1)
                    if (!keep(s,i,m,change)) return false;
            }
        }
        return true;
    }

    void finish(Board &s) {
        ++calls;
        if (!propagate(s)) return;
        Four lower{};
        if (!s.count(lower)) return;
        auto low = min_element(lower.begin(),lower.end());
        if (*low>=90) return;
        int i = s.branch(low-lower.begin());
        for (int b=1; b<=8; b*=2) if (s.list[i]&b) {
            Board child = s;
            if (child.force(i,b)) finish(child);
        }
    }

    bool special(const Word &w) const {
        for (int v=2; v<8; ++v) if (w[v]!=w[v%2]) return false;
        return w[0]==w[1] || (min(w[0],w[1])==1 && max(w[0],w[1])>=2);
    }

    void verify() {
        Board s;
        int bit = 16;
        for (int i=0; i<4; ++i) for (int j=0; j<profile[i]; ++j) {
            parts[i].push_back(bit);
            assert(s.force(index_of[15|bit],1<<i));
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
        for (int i=0; i<int(words.size()); ++i) if (least[i]==i) {
            ++examined;
            if (special(words[i])) { ++exceptions; continue; }
            Board child = s;
            bool ok = true;
            for (int x=0; x<4 && ok; ++x) for (int v=0; v<8; ++v)
                if (!child.force(index_of[opposite[v]+(1<<x)],1<<words[i][v])) {
                    ok = false;
                    break;
                }
            long long old = calls;
            if (ok) finish(child);
            largest = max(largest,calls-old);
        }
        cout << "words " << words.size() << " symmetries " << group.size()
             << " orbits " << examined << " special " << exceptions
             << " calls " << calls << " largest " << largest << endl;
    }
};

int main() {
    build_sites();
    Isolated().verify();
}
