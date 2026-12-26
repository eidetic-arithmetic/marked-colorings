// See Rainbow-4211.md.  Reuse the site, word and symmetry calculations.
#define LIMITED_RAINBOWS_LIBRARY
#include "limited_rainbows.cpp"

struct Pure : Test {
    long long alternating = 0;

    Pure() : Test({4,2,1,1}) {}

    // If all four colors have appeared, every sorted count must
    // still fit under the corresponding entry of the profile.
    bool fits(Four counts) const {
        sort(counts.rbegin(),counts.rend());
        if (!counts[3]) return true;
        return counts[0]<=4 && counts[1]<=2 && counts[2]<=1;
    }

    bool propagate(Board &s) const {
        bool changed = true;
        while (changed) {
            changed = false;
            for (auto &e: extensions) {
                Four f{};
                int seen = 0;
                for (int i: e) if (weight(s.list[i])==1) {
                    ++f[__builtin_ctz(s.list[i])];
                    seen |= s.list[i];
                }
                if (weight(seen)<3) continue;
                if (!fits(f)) return false;
                for (int i: e) if (weight(s.list[i])>1) {
                    int m = s.list[i];
                    for (int j=0; j<4; ++j) if (m>>j & 1) {
                        Four g = f;
                        ++g[j];
                        if (!fits(g)) m ^= 1<<j;
                    }
                    if (!m) return false;
                    if (m==s.list[i]) continue;
                    changed = true;
                    if (weight(m)==1) {
                        if (!s.force(i,m)) return false;
                    } else s.list[i] = m;
                }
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

    // Each neighbor already sees the four representatives.
    // A color is large there exactly if three rows supply it.
    bool alternates() const {
        int previous = -1;
        for (int v=0; v<8; ++v) {
            Four f{};
            for (int w: selected) ++f[words[w][v]];
            int j = find(f.begin(),f.end(),3)-f.begin();
            assert(j<4);
            if (!j || (v && j!=previous)) return false;
            previous = j;
        }
        return true;
    }

    void visit(Board &s, int d, int start) {
        ++prefixes[d];
        if (d==4) {
            if (alternates()) { ++alternating; return; }
            long long old = calls;
            finish(s);
            largest = max(largest,calls-old);
            return;
        }
        for (int i=start; i<int(words.size()); ++i) {
            selected[d] = i;
            if (least[i]<selected[0]) continue;
            bool ok = true;
            for (int v=0; v<8; ++v) {
                Four f{1,1,1,1};
                for (int k=0; k<=d; ++k) ++f[words[selected[k]][v]];
                if (!fits(f)) { ok=false; break; }
            }
            if (!ok || !canonical(d+1)) continue;
            Board child = s;
            for (int v=0; v<8; ++v) {
                int site = index_of[opposite[v]|(1<<d)];
                if (!child.force(site,1<<words[i][v])) { ok=false; break; }
            }
            if (!ok) continue;
            for (int b: opposite) {
                Four f{1,1,1,1};
                for (int k=0; k<4; ++k) {
                    int m = child.list[index_of[b|(1<<k)]];
                    if (weight(m)==1) ++f[__builtin_ctz(m)];
                }
                if (!fits(f)) { ok=false; break; }
            }
            if (ok) visit(child,d+1,i);
        }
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
        assert(opposite.size()==8);
        generate(0,{});
        symmetries();
        visit(s,0,0);
        cout << "words " << words.size() << " symmetries " << group.size()
             << " prefixes";
        for (auto n: prefixes) cout << ' ' << n;
        cout << " alternating " << alternating << " calls " << calls
             << " largest " << largest << endl;
    }
};

int main() {
    build_sites();
    Pure().verify();
}
