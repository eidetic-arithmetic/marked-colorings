// Integer replay for Five-Exchanges.md. C++17, assertions required.
#define FOUR_EXCHANGES_LIBRARY
#include "four_exchanges.cpp"

#include <cstdint>
using L = int64_t;
constexpr L scale = 100000000;
constexpr L reserve5 = scale/10000;

constexpr L coeff[] = {0,83075266,57791140,80217941,48489225,16695372};
constexpr L values[] = {0,
    0,21839823,53826866,61152014,58560449,116768749,
    75468706,134001995,122212824,126352384,207619184,112158238,
    46285011,92209783,87409020,95357045,162719857,126984791,
    122559607,90226958,500000000,238487758,242987634,228121498,
    228121498,228121498,233304628,
};

struct Test {
    int core;
    L w[64]; // units 1/10000
};
constexpr Test tests[] = {
    {1,{
        0,0,0,0,0,0,0,0,0,4477,-4477,0,0,0,0,0,
        586,0,91,0,9,13,-7,0,0,169,0,165,0,0,-30,1,
        -586,-91,0,0,-9,7,-13,0,0,0,-169,-165,0,30,0,-1,
        0,7,-7,0,0,4212,-4212,0,0,0,0,0,0,-719,719,0,
    }},
    {1,{
        0,0,0,-5875,-769,0,0,-221,0,2937,2938,0,-120,0,0,-216,
        385,0,60,0,-6,-8,-4,0,0,111,-1,108,9,0,20,-1,
        385,60,0,0,-6,-4,-8,0,0,-1,111,108,9,20,0,-1,
        11,-4,-4,-40,0,-2764,-2764,944,17,0,0,2,5528,-472,-472,0,
    }},
    {0,{
        0,0,0,0,0,-583,583,0,0,-583,583,0,0,0,0,0,
        0,0,0,0,583,0,0,1664,583,0,0,1664,0,0,0,-32,
        0,0,0,0,-583,0,0,-1664,-583,0,0,-1664,0,0,0,32,
        0,0,0,0,0,-1664,1664,0,0,-1664,1664,0,0,32,-32,0,
    }},
    {1,{
        0,-99,-99,-370,0,0,0,36,-99,-370,-370,2693,-481,-37,-37,-29,
        0,0,-481,-37,-100,-8,27,37,0,36,-37,-29,27,37,9,0,
        0,-481,0,-37,-100,27,-8,37,0,-37,36,-29,27,9,37,0,
        -100,27,27,9,-3571,80,80,99,-8,37,37,0,80,99,99,0,
    }},
    {1,{
        0,-524,-524,17,0,0,0,1320,-524,17,17,-365,-3143,-80,-80,366,
        0,0,-3143,-80,79,-1521,-7,1900,0,1320,-80,366,-7,1900,357,0,
        0,-3143,0,-80,79,-7,-1521,1900,0,-80,1320,366,-7,357,1900,0,
        79,-7,-7,357,1533,1379,1379,2982,-1521,1900,1900,0,1379,2982,2982,0,
    }},
    {0,{
        0,254,254,0,254,0,0,2080,254,0,0,-1184,155,0,0,908,
        254,0,155,0,0,-1184,0,908,0,2080,0,908,0,908,0,-385,
        254,155,0,0,0,0,-1184,908,0,0,2080,908,0,0,908,-385,
        0,0,0,0,2080,908,908,-385,-1184,908,908,-385,908,-385,-385,164,
    }},
    {0,{
        0,409,409,0,409,0,0,-325,409,0,0,95,262,0,0,165,
        409,0,262,0,0,95,0,165,0,-325,0,165,0,165,0,-267,
        409,262,0,0,0,0,95,165,0,0,-325,165,0,0,165,-267,
        0,0,0,0,-325,165,165,-267,95,165,165,-267,165,-267,-267,-14,
    }},
    {0,{
        0,2941,0,0,0,0,0,-50,0,0,0,-41,0,0,0,-211,
        0,0,0,0,0,-41,0,-211,0,-50,0,-211,0,-211,0,1076,
        -2941,0,0,0,0,0,41,-78,0,0,50,78,0,0,211,0,
        0,0,0,0,50,78,211,0,41,-78,211,0,211,0,-1076,0,
    }},
    {0,{
        0,0,1219,0,6460,0,0,-129,-6460,0,0,73,0,0,0,-258,
        -1219,0,0,0,0,-73,0,-496,0,129,0,496,0,258,0,0,
        0,0,0,0,0,0,-106,-552,0,0,88,377,0,0,83,446,
        0,0,0,0,-88,-377,-432,2363,106,552,432,-2363,-83,-446,0,0,
    }},
    {0,{
        0,0,-6460,0,1219,0,0,88,-1219,0,0,106,0,0,0,432,
        6460,0,0,0,0,-106,0,83,0,-88,0,-83,0,-432,0,0,
        0,0,0,0,0,0,73,377,0,0,129,552,0,0,497,-2363,
        0,0,0,0,-129,-552,-258,446,-73,-377,258,-446,-496,2363,0,0,
    }},
    {0,{
        0,-289,-289,0,-289,0,0,4621,-289,0,0,-1709,-285,0,0,-238,
        -289,0,-285,0,0,-1709,0,-238,0,4621,0,-238,0,-238,0,462,
        -289,-285,0,0,0,0,-1709,-238,0,0,4621,-238,0,0,-238,462,
        0,0,0,0,4621,-238,-238,462,-1709,-238,-238,462,-238,462,462,426,
    }},
    {0,{
        0,238,0,0,0,0,0,4434,0,0,0,1529,0,0,0,40,
        0,0,0,0,0,1529,0,40,0,4434,0,40,0,40,0,-90,
        -238,0,0,0,0,0,-1529,32,0,0,-4434,-32,0,0,-40,0,
        0,0,0,0,-4434,-32,-40,0,-1529,32,-40,0,-40,0,90,0,
    }},
    {1,{
        -316,-636,-636,2207,-366,0,0,0,-636,2207,2207,3534,-665,-780,-780,150,
        -366,0,-665,-780,-1697,-86,0,118,0,0,-780,150,0,118,217,0,
        -366,-665,0,-780,-1697,0,-86,118,0,-780,0,150,0,217,118,0,
        -1697,0,0,217,-7391,-897,-897,-270,-86,118,118,0,-897,-270,-270,0,
    }},
    {1,{
        -151,-519,-519,-1045,-174,0,0,0,-519,-1045,-1045,801,-965,-961,-961,57,
        -174,0,-965,-961,-767,-811,0,292,0,0,-961,57,0,292,731,0,
        -174,-965,0,-961,-767,0,-811,292,0,-961,0,57,0,731,292,0,
        -767,0,0,731,366,1959,1959,518,-811,292,292,0,1959,518,518,0,
    }},
    {1,{
        0,377,-43,3919,0,0,0,0,-334,509,-4428,0,-442,-37,-1269,892,
        0,0,-57,957,0,-1359,0,246,0,0,-1126,116,0,-88,-617,0,
        0,499,0,1163,0,0,156,400,0,312,0,-1008,0,71,-418,0,
        0,0,0,546,0,5330,-612,789,1203,172,-312,0,-4718,102,-891,0,
    }},
    {1,{
        0,168,-411,-2850,0,0,0,0,243,4819,-1969,0,321,1322,-372,-649,
        0,0,-544,-913,0,-604,0,-341,0,0,-693,1097,0,411,-274,0,
        0,222,0,-629,0,0,1479,-129,0,1285,0,-448,0,671,-43,0,
        0,0,0,-397,0,2370,-5801,-573,-874,384,-282,0,3431,970,-396,0,
    }},
    {0,{
        0,-1244,594,-368,-1365,-368,-368,658,1365,-86,585,-387,0,0,0,149,
        -594,-86,0,0,-131,1732,0,-667,-86,154,0,149,0,-667,0,-1031,
        1244,0,585,0,-131,0,-255,98,585,0,-1045,149,0,0,98,492,
        -131,0,0,0,233,-667,98,-1132,-1090,420,420,1132,420,-492,1031,0,
    }},
    {1,{
        1484,1064,1064,553,855,0,0,0,1064,553,553,-3446,110,2286,2286,1853,
        855,0,110,2286,572,-799,0,0,0,0,2286,1853,0,0,-1969,0,
        855,110,0,2286,572,0,-799,0,0,2286,0,1853,0,-1969,0,0,
        572,0,0,-1969,4237,-711,-711,-1116,-799,0,0,0,-711,-1116,-1116,0,
    }},
};

// Relabel the six points so the first four carry the common pattern,
// then read the two six-bit extensions.
L extension(int f, const int index[]) {
    int core=0, x=0, y=0, k=0;
    for (int i=0; i<4; ++i) core |= bit(f,index[15^(1<<i)])<<i;
    for (int i=0; i<16; ++i) if (pc(i)==2) {
        x |= bit(f,index[i|16])<<k;
        y |= bit(f,index[i|32])<<k;
        ++k;
    }
    L total=0;
    for (auto &r : tests) if (core==r.core)
        total+=r.w[x]*(r.w[x]+8*r.w[y]);
    return total;
}

void six_points() {
    int triple[20], index[64], n=0;
    for (int i=0; i<64; ++i) if (pc(i)==3) {
        index[i]=n;
        triple[n++]=i;
    }
    assert(n==20);
    vector<array<int,20>> permutations;
    vector<Pairing> pairings;
    array<int,6> p{0,1,2,3,4,5};
    do {
        array<int,20> act{};
        for (int i=0; i<20; ++i) {
            int y=0;
            for (int j=0; j<6; ++j) y|=bit(triple[i],j)<<p[j];
            act[i]=index[y];
        }
        permutations.push_back(act);
        if (p[0]>p[1] || p[2]>p[3] || p[4]>p[5] ||
            p[0]>p[2] || p[2]>p[4]) continue;
        Pairing r{};
        int x[8]{};
        for (int i=0; i<8; ++i) {
            for (int j=0; j<3; ++j) x[i]|=1<<p[2*j+bit(i,j)];
            r.vertex[i]=index[x[i]];
        }
        for (int i=0; i<6; ++i) {
            auto [a,b,c,d]=c3.sq[i];
            int base=x[a]&x[d];
            r.extra[i][0]=index[base|(x[a]^x[b])];
            r.extra[i][1]=index[base|(x[a]^x[c])];
        }
        pairings.push_back(r);
    } while (next_permutation(p.begin(),p.end()));
    assert(permutations.size()==720 && pairings.size()==15);

    static bool seen[1<<20];
    int count=0;
    L least=INT64_MAX;
    for (int f=0; f<(1<<20); ++f) if (!seen[f]) {
        ++count;
        L terms=0, weight=0;
        for (auto &act : permutations) {
            int g=0;
            for (int i=0; i<20; ++i) g|=bit(f,act[i])<<i;
            int rev=0;
            for (int i=0; i<20; ++i) rev|=bit(g,i)<<(19-i);
            for (int y : {g, g^((1<<20)-1), rev, rev^((1<<20)-1)}) {
                seen[y]=true;
                terms+=extension(y,index);
            }
        }
        for (auto &r : pairings) {
            int h=0, fixed=0, random=0;
            for (int i=0; i<8; ++i) h|=bit(f,r.vertex[i])<<i;
            for (int i=0; i<6; ++i) if (c3.sq[i].alternating(h)) {
                int a=bit(f,r.extra[i][0]), b=bit(f,r.extra[i][1]);
                if (a==b) fixed|=a<<i;
                else random|=1<<i;
            }
            for (int u=random; ; u=(u-1)&random) {
                int k=id[h][fixed|u];
                assert(k);
                weight+=values[k]*(64>>pc(random));
                if (!u) break;
            }
        }
        int cut[4]{};
        for (int i=0; i<20; ++i) for (int j=0; j<i; ++j)
            if (bit(f,i)!=bit(f,j)) ++cut[pc(triple[i]^triple[j])/2];
        // Common denominator 2880: 960 choices of marked matching,
        // 2880 relabelings, and 90,90,10 pairs at the three distances.
        L gap=2880*reserve5+32*(coeff[1]*cut[1]+coeff[2]*cut[2]+
               9*coeff[3]*cut[3])-3*weight-terms;
        assert(gap>=0);
        least=min(least,gap);
    }
    cout<<"six points: "<<count<<" orbits, least slack "<<least<<endl;
}

constexpr L infinity=1000*scale;
int canonical[65536], base4[65536][8];
L price[65536][33];

void four_tables() {
    // Shortest costs with ordinary cube edges alone.
    for (int f=0; f<65536; ++f) for (int x=0; x<8; ++x) {
        int d[16]{};
        for (int h=1; h<16; ++h) {
            d[h]=5;
            for (int b=1; b<=8; b*=2) if (b&h) {
                int a=h^b;
                d[h]=min(d[h],d[a]+(bit(f,x^a)^bit(f,x^h)));
            }
        }
        base4[f][x]=d[15];
    }
    fill(canonical,canonical+65536,-1);
    L total=0;
    int count=0;
    for (int f=0; f<65536; ++f) if (canonical[f]<0) {
        c4.group([&](int *p,int*,int flip) {
            int g=0;
            for (int i=0; i<16; ++i) g|=(bit(f,i)^flip)<<p[i];
            assert(canonical[g]<0 || canonical[g]==f);
            canonical[g]=f;
        });
        ++count;
        int w=c4.alternating(f), cut=0;
        for (int i=0; i<8; ++i) cut+=bit(f,i)^bit(f,15-i);
        int face[8]{}, which[8][6];
        for (int j=0; j<8; ++j) {
            auto lift=[=](int x){return embed(x,j/2,j%2);};
            for (int x=0; x<8; ++x) face[j]|=bit(f,lift(x))<<x;
            for (int i=0; i<6; ++i) {
                auto [a,b,c,d]=c3.sq[i];
                which[j][i]=c4.index[lift(a)][lift(a)^lift(d)];
            }
        }
        fill(price[f],price[f]+33,infinity);
        for (int z=w; ; z=(z-1)&w) {
            ++total;
            int cost=distance_sum(f,w,z);
            assert(0<=cost && cost<=32);
            L value=coeff[4]*cut;
            for (int j=0; j<8; ++j) {
                int mark=0;
                for (int i=0; i<6; ++i) mark|=bit(z,which[j][i])<<i;
                int k=id[face[j]][mark];
                assert(k);
                value+=values[k];
            }
            price[f][cost]=min(price[f][cost],value);
            if (!z) break;
        }
        // From now on the argument is a lower bound on the cost.
        for (int d=31; d>=0; --d)
            price[f][d]=min(price[f][d],price[f][d+1]);
    }
    cout<<"four-cubes: "<<count<<" sign orbits, "<<total<<" markings"<<endl;
}

using Action=array<int,16>;
int permute4(int f, const Action &p) {
    int g=0;
    for (int i=0; i<16; ++i) g|=bit(f,i)<<p[i];
    return g;
}
void five_cubes() {
    // Two opposite four-faces, with common coordinate numbering.
    static int part[65536][8];
    for (int f=0; f<65536; ++f) for (int i=0; i<8; ++i)
        for (int x=0; x<8; ++x)
            part[f][i]|=bit(f,embed(x,i/2,i%2))<<x;
    int count=0;
    L least=INT64_MAX;
    for (int a=0; a<65536; ++a) if (canonical[a]==a) {
        vector<pair<Action,int>> stabilizer;
        c4.group([&](int *p,int*,int flip) {
            Action u;
            copy(p,p+16,u.begin());
            int mask=flip*65535;
            if ((permute4(a,u)^mask)==a) stabilizer.emplace_back(u,mask);
        });
        for (int b=0; b<65536; ++b) if (canonical[b]>=a) {
            int face[10]{};
            face[8]=a;
            face[9]=b;
            bool omit=false;
            for (int j=0; j<8; ++j) {
                face[j]=part[a][j]|(part[b][j]<<8);
                if (canonical[face[j]]<a) {omit=true; break;}
            }
            if (omit) continue;
            for (auto &[u,mask] : stabilizer)
                if ((permute4(b,u)^mask)<b) {omit=true; break;}
            if (omit) continue;
            ++count;
            int cross[5]{};
            for (int i=0; i<5; ++i) cross[i]=pc(face[2*i]^face[2*i+1]);

            // Ordinary minimum for each opposite pair. Try every last
            // coordinate, using the four-dimensional table on the prefix.
            int cut=0, bound=0;
            for (int x=0; x<16; ++x) {
                cut+=bit(a,x)^bit(b,15-x);
                int best=5;
                for (int i=0; i<5; ++i) {
                    int low=(1<<i)-1, y=(x&low)|((x>>(i+1))<<i);
                    int j=2*i+bit(x,i);
                    int last=bit(face[j],15-y)^bit(face[j^1],15-y);
                    best=min(best,base4[face[j]][min(y,15-y)]+last);
                }
                bound+=best;
            }
            assert(bound>=cut && !((bound-cut)%2));
            for (int t=cut; t<=bound; t+=2) {
                // t is the sum for sixteen diagonals. On each facet
                // 2 * (sum for eight diagonals) + cross must be >= t.
                L gap=80*reserve5+5*(coeff[5]*cut-scale*t);
                for (int j=0; j<10; ++j) {
                    int minimum=(max(0,t-cross[j/2])+1)/2;
                    gap+=(minimum<=32 ? price[canonical[face[j]]][minimum]
                                      : infinity);
                }
                assert(gap>=0);
                least=min(least,gap);
            }
        }
    }
    cout<<"five-cubes: "<<count<<" representatives, least slack "<<least<<endl;
}

int choose(int n,int j) {
    if (j<0 || j>n) return 0;
    int x=1;
    for (int i=1; i<=j; ++i) x=x*(n-i+1)/i;
    return x;
}
void spectral() {
    // Round each summand up in units of 10^-8.
    for (int j=0; j<=10; ++j) {
        L total=0;
        for (int t=1; t<=5; ++t) {
            int z=0,d=choose(10,t)*choose(10,t);
            for (int i=0; i<=min(j,t); ++i)
                z+=(i%2 ? -1 : 1)*choose(j,i)*
                    choose(10-j+i,t)*choose(10-i,t-i);
            total+=(coeff[t]*(d-z)+2*d-1)/(2*d);
        }
        cout<<"level "<<j<<" ceiling "<<total<<endl;
        assert(total<=1469*scale/1000);
    }
}
int main() {
    classes();
    six_points();
    four_tables();
    five_cubes();
    spectral();
}
