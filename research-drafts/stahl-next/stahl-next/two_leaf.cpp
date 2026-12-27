// Nick Etz and Jason Gray, with OpenAI assistance.
// See Two-Leaf.md. Requires GCC with assertions enabled.
#include "shift_graph.hpp"
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <tuple>
#include <string>
using namespace std;

namespace {
using Small = uint64_t;
using Large = __uint128_t;
int count_bits(Small x) { return __builtin_popcountll(x); }
int first(Small x) { assert(x); return __builtin_ctzll(x); }
int pop(Large x) { return count_bits(Small(x)) + count_bits(Small(x >> 64)); }
int low(Large x) { return Small(x) ? first(Small(x)) : 64 + first(Small(x >> 64)); }
#define BITS(r,x) for (Small r = (x); r; r &= r-1)
constexpr Small three = (Small(1)<<56)-1, two = (Small(1)<<28)-1;
constexpr Large four = (Large(1)<<70)-1;

struct Cut {
    int a, b, c, I, J, need;
    // The three named groups are disjoint subsets of the ordinary nine.
    int tag(int x, int u, int v, int z) const {
        return count_bits(x&u)+(a+1)*(count_bits(x&v)+(b+1)*count_bits(x&z));
    }
};
const Cut cuts[] = {
    {1,0,0,1,1,1},
    {0,0,0,1,0,11}, {0,0,0,0,1,1}, {4,0,0,1,15,1},
    {4,4,0,33804,104840,1},
    {1,2,3,279573,1441788,1},
    {1,0,0, 3,2, 26}, {1,0,0, 3,1, 26},
    {2,0,0, 7,3, 44}, {2,0,0, 5,7, 26},
    {1,2,0, 5,23, 6}, {1,2,0, 21,23, 10},
    {2,0,0, 3,1, 11}, {1,0,0, 1,3, 31},
    {3,0,0, 1,6, 7}, {1,2,0, 7,23, 16},
    {2,0,0, 1,2, 7}, {2,2,0, 3,127, 6},
    {2,0,0, 7,2, 36}, {1,4,0, 84,501, 9},
    {1,2,3, 21844,1957246, 1}, {2,3,0, 676,2046, 4},
    {2,2,0, 27,79, 6}, {1,3,0, 21,87, 1},
    {1,2,0, 13,23, 14},
};
struct Test { Large I, J; int need; int i,u,v,z; Large weak; };
vector<Test> tests;
int index9[512];
shift_graph::Checker<2*610> ordinary;
shift_graph::Checker<2*1100> doubled;

// Q contains the five-sets with no special point, a single leaf, both
// leaves over a selected triple, or the center over a selected four-set.
// We can repeat all sites avoiding the center once.
void prove(Cut t, bool repeat = false) {
    const int u = (1<<t.a)-1, v = ((1<<t.b)-1)<<t.a;
    const int z = ((1<<t.c)-1)<<(t.a+t.b);
    vector<int> Q;
    int mult[4096]{};
    for (int x = 0; x < 4096; ++x) {
        if (count_bits(x) != 5) continue;
        int kind = x>>9;
        if (kind >= 5) continue;
        int j = t.tag(x,u,v,z);
        assert(j < 31);
        if (kind == 3 && !(t.I>>j&1)) continue;
        if (kind == 4 && !(t.J>>j&1)) continue;
        mult[x] = 1 + (repeat && kind != 4);
        for (int r = 0; r < mult[x]; ++r) Q.push_back(x);
    }
    vector<vector<int>> parts;
    int left = 4095;
    while (left) {
        int a = left & -left;
        left ^= a;
        vector<int> part{a};
        for (int m = left; m; m &= m-1) {
            int b = m & -m;
            bool ok = true;
            for (int x : Q) {
                if (bool(x&a) != bool(x&b) && mult[x] != mult[x^a^b]) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                part.push_back(b);
                left ^= b;
            }
        }
        parts.push_back(part);
    }
    int target = int(Q.size()) - (repeat ? 178 : 89) - t.need + 1;
    if (repeat) assert(!doubled.possible(Q, parts, target));
    else assert(!ordinary.possible(Q, parts, target));
}

// Flexible-Triple.md. For each tested position give its red and blue
// representatives, which can be different physical sites.
bool bound_flexible(Cut t, bool repeat, int f=511, int g=1, int e=511) {
    const int u = (1<<t.a)-1, v = ((1<<t.b)-1)<<t.a;
    const int z = ((1<<t.c)-1)<<(t.a+t.b);
    constexpr int a=1024, x=512, b=2048;
    vector<int> red, blue;
    auto slot = [&](int r, int s) { red.push_back(r); blue.push_back(s); };
    auto demand = [&](int m, int d) {
        int c[3]={a,x,b};
        if (count_bits(m)==3) { c[0]=a|x; c[1]=a|b; c[2]=x|b; }
        assert(0<=d && d<=3);
        // Retain the earlier enumeration order on a full row of singletons.
        if (d==3 && count_bits(m)==4) swap(c[1],c[2]);
        // Red uses the first d representatives, blue the last d.
        for (int i=0; i<d; ++i) slot(m|c[i],m|c[3-d+i]);
    };
    for (int m=0; m<512; ++m) {
        int j=t.tag(m,u,v,z);
        assert(j<31);
        if (count_bits(m)==5) {
            slot(m,m);
            if (repeat) slot(m,m);
        }
        if (count_bits(m)==4) {
            int base=2-(m==f ? g-1 : (m==e ? 1 : 0));
            demand(m,(m&f)&&(m&e) ? base+(t.J>>j&1) : 3);
            if (repeat) demand(m,(m&f)&&(m&e) ? base : 3);
        }
        if (count_bits(m)==3) {
            int d=max({(t.I>>j&1), (m&f)?0:g,(m&e)?0:2});
            demand(m,d);
            if (repeat) demand(m,d);
        }
    }
    vector<vector<int>> parts={{a,x,b}};
    for (int m : {u,v,z,511-u-v-z})
        for (int w : {m&f,m&~f}) for (int y : {w&e,w&~e}) if (y) {
            vector<int> part;
            for (int i=y; i; i&=i-1) part.push_back(i&-i);
            parts.push_back(part);
        }
    int target=int(red.size()) - (repeat ? 178 : 89) - t.need + 1;
    return !(repeat ? doubled.possible_slots(red,blue,parts,target) : ordinary.possible_slots(red,blue,parts,target));
}

void prove_flexible(Cut t, bool repeat, int f=511, int g=1) {
    assert(bound_flexible(t,repeat,f,g));
}

// Extra-Triple.md. Index -1 for either global inequality.
// Some ordinary tests have enough slack to cover the entire exception.
int extra_checks=0;
void prove_exception(Cut t, bool repeat, int index, int g) {
    assert(g==2 || g==3);
    if (index==4 || index==5 || index==17 || index==19 ||
        index==20 || index==22 || index==24 || (g==2 && index==10)) {
        assert(!repeat);
        t.need+=g-1;
        prove_flexible(t,false);
        ++extra_checks;
        return;
    }
    auto group=[](int d,int start) { return ((1<<d)-1)<<start; };
    for (int p=0; p<=t.a; ++p)
    for (int q=0; q<=t.b; ++q)
    for (int r=0; r<=t.c; ++r) {
        int s=4-p-q-r;
        if (s<0 || s+t.a+t.b+t.c>9) continue;
        int f=group(p,0)|group(q,t.a)|group(r,t.a+t.b)|group(s,t.a+t.b+t.c);
        assert(count_bits(f)==4);
        prove_flexible(t,repeat,f,g);
        ++extra_checks;
    }
}

// Two-Doubles.md. Pay for a second exceptional row by one unit,
// then check the residual orbits directly.
bool twin = false;
int sum_target = 82;
int quad9[126];
using Orbit = array<int,5>;
set<Orbit> certified;
long long reached, placements, switched;

Orbit orbit(int i, int u, int v, int z, int f, int g) {
    Cut t=cuts[i];
    int p=t.tag(f,u,v,z), q=t.tag(g,u,v,z);
    return {i,min(p,q),max(p,q),t.tag(f&g,u,v,z),count_bits(f&g)};
}

void two_rows() {
    for (int g : {23,51,113}) {
        assert(count_bits(g)==4 && count_bits(15&g)>0 && g!=15);
        assert(bound_flexible({0,0,0,1,1,56},false,15,2,g));
    }
    prove_exception({0,0,0,1,1,82},true,-1,2);
    const int cases[][3] = {
        {7,15,113}, {7,15,23},
        {13,15,113}, {13,15,51}, {13,15,23},
        {14,15,23}, {14,57,89}, {14,15,113}, {14,15,57},
        {15,15,23},
        {16,15,23}, {16,15,51}, {16,15,113},
        {16,15,29}, {16,29,45}, {16,15,53},
    };
    for (auto [i,f,g] : cases) {
        Cut t=cuts[i];
        int u=(1<<t.a)-1, v=((1<<t.b)-1)<<t.a;
        assert(!t.c && count_bits(f)==4 && count_bits(g)==4 && f!=g && (f&g));
        assert(bound_flexible(t,false,f,2,g));
        certified.insert(orbit(i,u,v,0,f,g));
    }
}

set<int> weak_tags(Cut t) {
    set<int> weak;
    t.need+=2;
    if (bound_flexible(t,false)) return weak;
    --t.need;
    auto group=[](int d,int start) { return ((1<<d)-1)<<start; };
    int u=group(t.a,0), v=group(t.b,t.a), z=group(t.c,t.a+t.b);
    for (int p=0; p<=t.a; ++p)
    for (int q=0; q<=t.b; ++q)
    for (int r=0; r<=t.c; ++r) {
        int s=4-p-q-r;
        if (s<0 || s+t.a+t.b+t.c>9) continue;
        int f=group(p,0)|group(q,t.a)|group(r,t.a+t.b)|group(s,t.a+t.b+t.c);
        if (!bound_flexible(t,false,f,2)) {
            Cut a=t;
            --a.need;
            assert(bound_flexible(a,false,f,2));
            weak.insert(t.tag(f,u,v,z));
        }
    }
    return weak;
}

void check_two(Large H, Large K) {
    vector<const Test*> tight;
    Large allowed=K;
    for (const auto& t : tests) {
        int score=pop(H&t.I)+pop(K&t.J);
        // At pattern 0, score zero puts every double through one point.
        if ((t.i==0 && !score) || score<t.need-1) return;
        if (score==t.need-1) {
            allowed &= t.weak;
            tight.push_back(&t);
        }
    }
    ++reached;
    for (Large a=allowed; a; a&=a-1)
    for (Large b=a&(a-1); b; b&=b-1) {
        int f=quad9[low(a)], g=quad9[low(b)];
        if (!(f&g)) continue;
        ++placements;
        bool excluded=false;
        for (auto t : tight) {
            if (certified.count(orbit(t->i,t->u,t->v,t->z,f,g))) {
                excluded=true;
                break;
            }
            // Switch to y=t->u, using cut 8 at x and the other common point.
            if (t->i==7 && (f&g&t->u) && count_bits(f&g)==2) {
                assert(pop(H)+pop(K&t->J)==25);
                assert(25+2+16<cuts[8].need);
                ++switched;
                excluded=true;
                break;
            }
        }
        assert(excluded);
    }
}

void prepare_cuts(int mode) {
    auto check=[&](Cut t, bool repeat=false, int index=-1) {
        if (mode>=2) prove_exception(t,repeat,index,mode);
        else if (mode==1) prove_flexible(t,repeat);
        else prove(t,repeat);
    };
    int h = 0, k = 0;
    for (int t = 0; t < 512; ++t) {
        if (count_bits(t) == 3) index9[t] = h++;
        if (count_bits(t) == 4) { quad9[k]=t; index9[t]=k++; }
    }
    assert(h == 84 && k == 126);
    if (twin) two_rows();
    else {
        check({0,0,0,1,1,56});
        check({0,0,0,1,1,82}, true);
    }
    for (int i=0; i<int(size(cuts)); ++i) {
        Cut t=cuts[i];
        set<int> weak;
        if (twin) weak=weak_tags(t);
        else check(t,false,i);
        for (int u = 0; u < 512; ++u) if (count_bits(u) == t.a)
        for (int v = 0; v < 512; ++v) if (!(u&v) && count_bits(v) == t.b)
        for (int z = 0; z < 512; ++z) if (!(z&(u|v)) && count_bits(z) == t.c) {
            Test row{0,0,t.need,i,u,v,z,0};
            for (int x = 0; x < 512; ++x) {
                int j = t.tag(x,u,v,z);
                assert(j < 31);
                if (count_bits(x) == 3 && (t.I>>j&1)) row.I |= Large(1)<<index9[x];
                if (count_bits(x) == 4 && (t.J>>j&1)) row.J |= Large(1)<<index9[x];
                if (count_bits(x) == 4 && weak.count(j)) row.weak |= Large(1)<<index9[x];
            }
            tests.push_back(row);
        }
    }
    if (twin) cout << "two-row orbits " << certified.size() << endl;
    else if (mode>=2) cout << "multiplicity " << mode << ", graph tests " << extra_checks << endl;
    cout << "cut certificates " << 2+size(cuts) << ", placements " << tests.size()
         << ", graph calls " << ordinary.nodes << " + " << doubled.nodes << endl;
}

// On eight points use the numeric order of the two-, three- and four-sets.
vector<int> pairs8, triples8, quads8;
int index8[256];
Small disjoint[56];
Small meeting(Small M) {
    Small result = three;
    BITS(r,M) result &= ~disjoint[first(r)];
    return result;
}

// Canonical label for a family of triples by ordering degrees and
// minimizing the mask over all permutations within each degree class.
Small canonical(Small M) {
    array<int,8> degree{}, order;
    iota(order.begin(),order.end(),0);
    BITS(r,M) {
        int t = triples8[first(r)];
        BITS(q,t) ++degree[first(q)];
    }
    sort(order.begin(),order.end(),[&](int i, int j) {
        return tie(degree[i],i) < tie(degree[j],j);
    });
    Small best = three;
    auto label = [&](auto self, int pos) -> void {
        if (pos == 8) {
            int new_bit[8];
            for (int i = 0; i < 8; ++i) new_bit[order[i]] = 1<<i;
            Small image = 0;
            BITS(r,M) {
                int t = 0;
                BITS(q,triples8[first(r)]) t |= new_bit[first(q)];
                image |= Small(1)<<index8[t];
            }
            best = min(best,image);
            return;
        }
        int end = pos;
        while (end < 8 && degree[order[end]] == degree[order[pos]]) ++end;
        do self(self,end); while (next_permutation(order.begin()+pos,order.begin()+end));
    };
    label(label,0);
    return best;
}

// Masks deleted by a complementary four-set J and the reverse lists.
Small lower2[70], lower3[70], split[70], reducible[70];
Large avoiding2[28], avoiding3[56];
void prepare_eight() {
    for (int t = 0; t < 256; ++t) {
        if (count_bits(t) == 2) pairs8.push_back(t);
        if (count_bits(t) == 3) {
            index8[t] = triples8.size();
            triples8.push_back(t);
        }
        if (count_bits(t) == 4) quads8.push_back(t);
    }
    assert(pairs8.size()==28 && triples8.size()==56 && quads8.size()==70);
    for (int i = 0; i < 56; ++i)
        for (int j = 0; j < 56; ++j)
            if (!(triples8[i]&triples8[j])) disjoint[i] |= Small(1)<<j;
    for (int j = 0; j < 70; ++j) {
        int J = quads8[j];
        for (int i = 0; i < 28; ++i) {
            int e = pairs8[i];
            if ((J&e) == e) lower2[j] |= Small(1)<<i;
            else avoiding2[i] |= Large(1)<<j;
            if (count_bits(J&e) == 1) {
                split[j] |= Small(1)<<i;
                if ((J^e) < J) reducible[j] |= Small(1)<<i;
            }
        }
        for (int i = 0; i < 56; ++i) {
            if ((J&triples8[i]) == triples8[i]) lower3[j] |= Small(1)<<i;
            else avoiding3[i] |= Large(1)<<j;
        }
    }
}

long long rooted, checked;
int closures;
void check(Small L, Small M, Small N, Large P) {
    int h = count_bits(L)+count_bits(M), k = count_bits(N)+pop(P);
    int n = count_bits(N), m = count_bits(M);
    if (h+pop(P) < 26-twin) return;
    int dh[9]{}, dk[9]{};
    Large H = 0, K = 0;
    auto add = [](Large& mask, int* degrees, int t) {
        mask |= Large(1)<<index9[t];
        BITS(r,t) ++degrees[first(r)];
    };
    BITS(r,L) add(H,dh,256+pairs8[first(r)]);
    BITS(r,M) add(H,dh,triples8[first(r)]);
    BITS(r,N) add(K,dk,256+triples8[first(r)]);
    for (Large r = P; r; r &= r-1) add(K,dk,255^quads8[low(r)]);
    assert(pop(H)==h && pop(K)==k);
    for (int i = 0; i < 8; ++i) {
        if (make_pair(h-dh[i]+dk[i],dk[i]) > make_pair(m+n,n)) return;
    }
    ++checked;
    if (twin) return check_two(H,K);
    for (auto t : tests)
        if (pop(H&t.I)+pop(K&t.J) < t.need) return;
    assert(false && "surviving green pair");
}

// Bound how much the two global scores can increase. Greedily inject
// possible new J's into single current members of H they would delete,
// and allow a second copy of each target for the doubled score.
bool could_reach(Small L, Small M, Large choices, int h, int k) {
    if (h+k >= 56 && 2*h+k >= sum_target) return true;
    int single = 0, twice = 0;
    Small L2 = L, M2 = M;
    auto pay = [](Small& available, Small mask) {
        Small hit = available & mask;
        if (!hit) return false;
        available ^= hit & -hit;
        return true;
    };
    for (Large r = choices; r; r &= r-1) {
        int j = low(r);
        if (pay(M,lower3[j]) || pay(L,lower2[j])) continue;
        ++single;
        if (pay(M2,lower3[j]) || pay(L2,lower2[j])) continue;
        ++twice;
    }
    return h+k+single >= 56 && 2*h+k+twice >= sum_target;
}

// M and L shrink, N is fixed, P grows. P records the complements J
// in the eight points of all green four-sets avoiding the chosen point.
void extend(Small L, Small M, Small N, Large P, int start, Small sym) {
    ++rooted;
    int m = count_bits(M), n = count_bits(N);
    int h = m+count_bits(L), k = n+pop(P);
    if (h < 11-twin || 9*(m+n) < 6*m+4*k || m+n < 31 || h+n < 26-twin) return;
    if (h+k >= 56 && 2*h+k >= sum_target && 6*h+4*k <= 9*(m+n))
        check(L,M,N,P);
    Large choices = (four & ~P) & (four<<start);
    if (!could_reach(L,M,choices,h,k)) return;
    for (Large r = choices; r; r &= r-1) {
        int j = low(r);
        if (reducible[j] & sym) continue;
        Small nextM = M & ~lower3[j], nextL = L & ~lower2[j];
        if (count_bits(nextM)+n < 31 || count_bits(nextM)+count_bits(nextL) < 11-twin)
            continue;
        Large closure = four;
        BITS(q,nextM) closure &= avoiding3[first(q)];
        BITS(q,nextL) closure &= avoiding2[first(q)];
        assert(!(P & ~closure) && ((closure>>j)&1));
        if (low(closure^P) != j || meeting(nextM) != N) continue;
        extend(nextL,nextM,N,closure,j+1,sym & ~split[j]);
    }
}

void orient(Small A, Small N) {
    assert(meeting(A)==N && meeting(N)==A);
    Small sym = 0;
    for (int i = 0; i < 28; ++i) {
        bool ok = true;
        int e = pairs8[i];
        BITS(r,A) {
            int t = triples8[first(r)];
            if (count_bits(t&e)==1 && !(A>>index8[t^e]&1)) ok = false;
        }
        if (ok) sym |= Small(1)<<i;
    }
    extend(two,A,N,0,0,sym);
}

void list_pairs() {
    array<set<Small>,29> levels;
    levels[0].insert(0);
    for (int s = 0; s <= 28; ++s) {
        for (Small A : levels[s]) {
            Small N = meeting(A);
            assert(s == count_bits(A) && s <= count_bits(N) && meeting(N)==A);
            if (s+count_bits(N) >= 31) {
                ++closures;
                orient(A,N);
                orient(N,A);
            }
            BITS(r,three^A) {
                Small Y = N & ~disjoint[first(r)];
                if (count_bits(Y) < 16) continue;
                Small X = meeting(Y);
                int q = count_bits(X);
                assert(q>s);
                if (q <= count_bits(Y)) {
                    assert(q <= 28);
                    levels[q].insert(canonical(X));
                }
            }
        }
    }
}
} // namespace

int main(int argc, char** argv) {
    assert(argc==1 || argc==2);
    string option=argc==1 ? "" : argv[1];
    int mode=option=="" ? 0 : option=="--flexible" ? 1 :
             option=="--double" ? 2 : option=="--triple" ? 3 :
             option=="--two-doubles" ? 4 : -1;
    assert(mode>=0);
    twin=mode==4;
    if (twin) sum_target=80;
    prepare_cuts(mode);
    prepare_eight();
    list_pairs();
    if (twin) cout << "weak pairs " << reached << ", row placements " << placements
                   << ", changed pivot " << switched << endl;
    cout << "large triple pairs " << closures << ", rooted nodes " << rooted
         << ", tests of green pairs " << checked << endl;
}
