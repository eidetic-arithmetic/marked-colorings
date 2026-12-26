// Integer replay for Thirteen-Cubes.md. Give thirteen_cubes.txt on standard input.
// For Thirteen-Signs.md give --clipped and thirteen_signs.txt instead.
#define FOUR_EXCHANGES_LIBRARY
#include "four_exchanges.cpp"
#include <cstdint>
#include <limits>
#include <string>

namespace {
bool clipped = false;
using I = int64_t;
using Wide = __int128_t;
using Mask = uint32_t;
constexpr I scale = 1000000000000LL;
constexpr I error = scale/1000;
constexpr I infinity = 1000*scale;
I a[4], b[6], s[28], c[5], adjust[28];
constexpr int masks = 222;
I Q[3][64][64], Z[2][masks][masks];

void coefficients() {
    auto read=[]() {
        I x;
        cin>>x;
        assert(cin && -12*scale<=x && x<=12*scale);
        return x;
    };
    for (auto &v:a) {v=read();assert(v>=0);}
    for (auto &v:b) v=read();
    for (int j=1;j<=27;++j) s[j]=read();
    for (int j=1;j<=4;++j) c[j]=read();
    adjust[19]=read();
    for (int j=21;j<=27;++j) adjust[j]=read();
    // A sparse vector consists of its type, support size and index-value pairs.
    auto gram=[](auto &G, int n, int types) {
        int count;
        cin>>count;
        assert(cin && 0<=count && count<=256);
        for (int row=0;row<count;row++) {
            int t,k;
            cin>>t>>k;
            assert(cin && 0<=t && t<types && k>=1 && k<=n);
            vector<I> v(n);
            for (int j=0;j<k;j++) {
                int i; I w;
                cin>>i>>w;
                assert(cin && i>=0 && i<n && !v[i] && abs(w)<=4000000);
                v[i]=w;
            }
            for (int i=0;i<n;i++) for (int j=0;j<n;j++) G[t][i][j]+=v[i]*v[j];
        }
    };
    gram(Q,64,3);
    gram(Z,masks,2);
}

I choose(int n,int j) {
    if (j<0 || n<j) return 0;
    I v=1;
    for (int i=1;i<=j;i++) v=v*(n-i+1)/i;
    return v;
}
I den=1;
Wide level(int m,int j,int i) {
    I h=choose(m,i), z=h*h;
    for (int l=0;l<=i;l++) {
        I u=choose(m-j,i-l);
        z-=(l%2?-1:1)*choose(j,l)*u*u;
    }
    return Wide(den/(2*h*h))*z;
}
void spectrum() {
    for (int m:{12,13}) for (int i=1;i<=m-8;i++) {
        I h=choose(m,i);
        den=lcm(den,2*h*h);
    }
    assert(den==1325095200);
    Wide qmax=0;
    for (int j=0;j<=12;j+=(clipped?1:2)) {
        Wide q=0;
        for (int i=1;i<=4;i++) q+=c[i]*level(12,j,i);
        qmax=max(qmax,q);
    }
    for (int j=clipped?0:1;j<=13;j+=(clipped?1:2)) {
        Wide p[6]{}, rhs=Wide(den)*(b[0]+2*error)+qmax;
        for (int i=1;i<=5;i++) {
            p[i]=level(13,j,i);
            rhs+=b[i]*p[i];
        }
        if (clipped) {
            for (I x:a) assert(x==0);
            assert(rhs*125<153*Wide(den)*scale);
            continue;
        }
        Wide lhs=a[0]*p[1]+a[1]*p[2]+a[2]*(2*p[5]-p[1]-p[4])
                +a[3]*(2*p[5]-p[2]-p[3]);
        assert(lhs>=Wide(den)*scale);
        if (j==1) assert(lhs==Wide(den)*scale);
        assert(rhs*200<599*Wide(den)*scale);
    }
    cout<<"spectrum OK"<<endl;
}

Wide flag(int f,const int *idx) {
    int k=0,u=0,v=0,t=0;
    for (int i=0;i<4;i++) k|=bit(f,idx[15^(1<<i)])<<i;
    if (k!=0 && k!=1 && k!=3) return 0;
    for (int i=0;i<16;i++) if (pc(i)==2) {
        u|=bit(f,idx[i|16])<<t;
        v|=bit(f,idx[i|32])<<t;
        ++t;
    }
    auto &G=Q[pc(k)];
    return G[u][u]+Wide(11)*G[u][v];
}
void triples() {
    int idx[64],triple[20],n=0,d[20][20];
    for (int i=0;i<64;i++) if (pc(i)==3) {triple[n]=i;idx[i]=n++;}
    for (int i=0;i<20;i++) for (int j=0;j<20;j++) d[i][j]=pc(triple[i]^triple[j])/2;
    auto pairs=matchings();
    array<int,6> p{0,1,2,3,4,5};
    vector<array<int,20>> perm;
    do {
        array<int,20> v{};
        for (int i=0;i<n;i++) {
            int u=0;
            for (int j=0;j<6;j++) u|=bit(triple[i],j)<<p[j];
            v[i]=idx[u];
        }
        perm.push_back(v);
    } while (next_permutation(p.begin(),p.end()));
    assert(pairs.size()==15 && perm.size()==720);
    static bool seen[1<<20];
    int count=0;
    Wide least=Wide(infinity)*100000;
    for (int f=0;f<(1<<20);f++) if (!seen[f]) {
        count++;
        Wide gap=Wide(2880)*(b[0]+error);
        for (auto &v:perm) {
            int g=0,r=0;
            for (int i=0;i<n;i++) {
                g|=bit(f,v[i])<<i;
                r|=bit(f,v[i])<<(19-i);
            }
            for (int u:{g,r}) for (int h:{u,u^((1<<20)-1)}) {
                seen[h]=true;
                gap-=flag(h,idx);
            }
        }
        for (const auto &pair:pairs) {
            int color=0,mark=0,random=0;
            for (int i=0;i<8;i++) color|=bit(f,pair.vertex[i])<<i;
            for (int i=0;i<6;i++) if (c3.sq[i].alternating(color)) {
                int x=bit(f,pair.extra[i][0]), y=bit(f,pair.extra[i][1]);
                if (x==y) mark|=x<<i; else random|=1<<i;
            }
            for (int u=random; ;u=(u-1)&random) {
                int k=id[color][mark|u];assert(k);
                gap-=3*(64>>pc(random))*s[k];
                if (!u) break;
            }
        }
        for (int i=0;i<n;i++) for (int j=0;j<i;j++) {
            int cut=bit(f,i)^bit(f,j), r=d[i][j];
            gap+=(r==3?288:32)*b[r]*cut;
            if (r==1) gap-=32*a[0]*cut;
            if (r==2) {
                int g=2;
                for (int k=0;k<n;k++) if (d[i][k]==1 && d[k][j]==1)
                    g=min(g,(bit(f,i)^bit(f,k))+(bit(f,k)^bit(f,j)));
                gap-=32*a[1]*g;
            }
        }
        assert(gap>=0);
        least=min(least,gap);
    }
    assert(count==690);
    cout<<"six points: "<<count<<" orbits, least slack "<<I(least)<<endl;
}

// For each signed facet, order the eight opposite pairs using the
// smaller endpoint. The threshold code stores floor(distance / 2).
constexpr int power[9]={1,3,9,27,81,243,729,2187,6561};
struct Index {
    int orbit, weight[8], upper[8];
};
Index info[65536];
I price[masks][3][6561]; // ordinary scores, or the two parity corrections
using Action=array<int,16>;
int permute(int f,const Action &p) {
    int g=0;
    for (int i=0;i<16;i++) g|=bit(f,i)<<p[i];
    return g;
}
// Return the number of active axes for an affine parity coloring.
int parity_rank(int f,int n) {
    int a=0;
    for (int j=0;j<n;j++) a|=(bit(f,1<<j)^bit(f,0))<<j;
    for (int i=0;i<(1<<n);i++)
        if ((bit(f,i)^bit(f,0))!=(pc(i&a)%2)) return -1;
    return pc(a);
}
void four_tables() {
    for (int f=0;f<256;f++) for (int z=0;z<64;z++) {
        if (id[f][z]==19) assert(parity_rank(f,3)==2);
        if (id[f][z]>=21) assert(parity_rank(f,3)==3);
    }
    for (int f=0;f<65536;f++) {
        info[f].orbit=-1;
        for (int x=0;x<8;x++) {
            int v[16]{};
            for (int i=1;i<16;i++) {
                v[i]=5;
                for (int j=1;j<16;j*=2) if (i&j)
                    v[i]=min(v[i],v[i^j]+(bit(f,x^i)^bit(f,x^i^j)));
            }
            info[f].upper[x]=v[15];
        }
    }
    int count=0;
    I total=0;
    for (int f=0;f<65536;f++) if (info[f].orbit<0) {
        int k=count++;
        assert(k<masks);
        c4.group([&](int *p,int*,int flip) {
            Action u;
            copy(p,p+16,u.begin());
            auto &item=info[permute(f,u)^(flip*65535)];
            assert(item.orbit<0 || item.orbit==k);
            item.orbit=k;
            for (int i=0;i<8;i++) item.weight[min(p[i],15-p[i])]=power[i];
        });
        for (auto &row:price[k]) fill(row,row+6561,infinity);
        int w=c4.alternating(f),cut=0;
        for (int i=0;i<8;i++) cut+=bit(f,i)^bit(f,15-i);
        int face[8]{}, which[8][6];
        for (int j=0;j<8;j++) {
            auto lift=[=](int x){return embed(x,j/2,j%2);};
            for (int x=0;x<8;x++) face[j]|=bit(f,lift(x))<<x;
            for (int i=0;i<6;i++) {
                auto [a,b,c,d]=c3.sq[i];
                which[j][i]=c4.index[lift(a)][lift(a)^lift(d)];
            }
        }
        // The orbits of parity on two, three and four coordinates.
        int parity=parity_rank(f,4);
        if (parity>=2) assert(f==(parity==2?4080:parity==3?15555:27030));
        for (int z=w; ; z=(z-1)&w) {
            ++total;
            int d[8], code=0;
            distance_sum(f,w,z,d);
            for (int i=0;i<8;i++) code+=power[i]*(d[i]/2);
            I value=b[4]*cut,h3=0,h4=0;
            for (int j=0;j<8;j++) {
                int mark=0;
                for (int i=0;i<6;i++) mark|=bit(z,which[j][i])<<i;
                int t=id[face[j]][mark];
                assert(t);
                value+=s[t];
                if (t==19) h3+=adjust[t];
                if (t>=21) h4+=adjust[t];
            }
            I v[3]={value,value+(parity==2?h3:-h3),value+(parity==3?h4:-h4)};
            for (int t=0;t<3;t++) price[k][t][code]=min(price[k][t][code],v[t]);
            if (!z) break;
        }
        for (auto &row:price[k]) for (int q=6560;q>=0;q--)
            for (int i=0;i<8;i++) if (q/power[i]%3)
                row[q-power[i]]=min(row[q-power[i]],row[q]);
    }
    assert(count==masks && total==17109811);
    cout<<"four-cubes: "<<count<<" sign orbits, "<<total<<" markings"<<endl;
}

int rep(int x) { return min(x,31-x); }
struct Coordinate {
    int mate, cross, power;
};

struct Check {
    // For each opposite pair u and facet j, mate is the other
    // opposite pair using the same four-face diagonal in j.
    Coordinate data[16][10];
    int low[16], high[16], d[16], order[16], code[10]{};
    const I *table[10];
    Wide base, least=Wide(infinity)*100000;
    I checked=0;

    void lists(int i,int first,int second) {
        if (i==16) {
            ++checked;
            Wide gap=base-12*a[2]*first-6*a[3]*second;
            if (clipped) gap-=30*scale*accumulate(d,d+16,0);
            for (int j=0;j<10;j++) gap+=6*table[j][code[j]];
            assert(gap>=0);
            least=min(least,gap);
            return;
        }
        int u=order[i];
        for (int v=low[u];v<=high[u];v+=2) {
            d[u]=v;
            int step[10],j=0;
            for (;j<10;j++) {
                auto [k,last,w]=data[u][j];
                // The unassigned entries are at their least values.
                int x=max(0,v-last)/2, y=max(0,d[k]-data[k][j].cross)/2;
                step[j]=max(x-y,0)*w;
                code[j]+=step[j];
                if (table[j][code[j]]==infinity) {code[j]-=step[j];break;}
            }
            if (j==10) {
                int f=first,g=second;
                for (int l=0;l<i;l++) {
                    int k=order[l],r=pc(u^k);
                    if (r==1 || r==4) f+=min(d[k],v);
                    else g+=min(d[k],v);
                }
                lists(i+1,f,g);
            }
            while (j) {--j;code[j]-=step[j];}
        }
        d[u]=low[u];
    }

    void run(const int *face) {
        int cut=0,mode=0;
        int direction[5],r=0;
        bool parity=true;
        for (int i=0;i<5;i++) {
            direction[i]=face[2*i]^face[2*i+1];
            if (direction[i]==65535) ++r;
            else if (direction[i]!=0) parity=false;
        }
        if (parity && (r==3 || r==4)) mode=r-2;
        for (int x=0;x<16;x++) {
            low[x]=d[x]=bit(face[8],x)^bit(face[9],15-x);
            cut+=d[x];
            high[x]=clipped ? low[x]+2 : 5;
            order[x]=x;
        }
        for (int j=0;j<10;j++) {
            const auto &item=info[face[j]];
            table[j]=price[item.orbit][mode];
            for (int x=0;x<16;x++) {
                int u=rep(embed(x,j/2,j%2)), v=rep(embed(15-x,j/2,j%2));
                int last=bit(direction[j/2],15-x), y=min(x,15-x);
                data[u][j]={v,last,item.weight[y]};
                high[u]=min(high[u],item.upper[y]+last);
            }
        }
        sort(order,order+16,[&](int x,int y){return high[x]>high[y];});
        // A separate scale of 480 clears all five-cube denominators.
        base=480*Wide(error)+30*b[5]*cut;
        int diff[5]{};
        for (int i=0;i<5;i++) {
            int w=direction[i];
            for (int x=0;x<16;x++) for (int y=0;y<x;y++)
                diff[pc(x^y)]+=bit(w,x)^bit(w,y);
            int p=info[face[2*i]].orbit, q=info[face[2*i+1]].orbit;
            for (int j=0;j<2;j++) {
                auto &G=Z[j];
                int multiplier=(j==0?8:8-pc(w));
                base-=48*(Wide(G[p][p])+G[q][q])+Wide(108)*multiplier*G[p][q];
            }
        }
        int times[5]={0,3,2,3,12};
        for (int i=1;i<=4;i++) base+=times[i]*c[i]*diff[i];
        lists(0,0,0);
    }
};

void five_cubes() {
    static int part[65536][8];
    for (int f=0;f<65536;f++) for (int i=0;i<8;i++)
        for (int x=0;x<8;x++) part[f][i]|=bit(f,embed(x,i/2,i%2))<<x;
    Check check;
    int count=0;
    bool seen[masks]{};
    for (int f=0;f<65536;f++) if (!seen[info[f].orbit]) {
        int k=info[f].orbit;
        seen[k]=true;
        vector<pair<Action,int>> stabilizer;
        c4.group([&](int *p,int*,int flip) {
            Action u;
            copy(p,p+16,u.begin());
            int mask=flip*65535;
            if ((permute(f,u)^mask)==f) stabilizer.emplace_back(u,mask);
        });
        for (int g=0;g<65536;g++) if (info[g].orbit>=k) {
            int face[10]{};
            face[8]=f;
            face[9]=g;
            bool omit=false;
            for (int j=0;j<8;j++) {
                face[j]=part[f][j]|(part[g][j]<<8);
                if (info[face[j]].orbit<k) {omit=true;break;}
            }
            if (omit) continue;
            for (auto &[u,mask]:stabilizer)
                if ((permute(g,u)^mask)<g) {omit=true;break;}
            if (!omit) {++count;check.run(face);}
        }
    }
    assert(count==648843);
    cout<<"five-cubes: "<<count<<" representatives, "<<check.checked
        <<" lists, least slack "<<I(check.least)<<endl;
}
}
int main(int argc, char **argv) {
    if (argc==2 && string(argv[1])=="--clipped") clipped=true;
    else assert(argc==1);
    coefficients();
    spectrum();
    classes();
    triples();
    four_tables();
    five_cubes();
}
