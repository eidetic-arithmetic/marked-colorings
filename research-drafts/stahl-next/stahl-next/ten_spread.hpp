#pragma once
// Optional pruning for large fibers of a fixed sum. See Matching-46.md.
namespace Spread {
constexpr uint64_t ones = 0x1111111111111111ULL;
using Key = array<int,6>;
struct Option {
    Edges changes;
    Key bit;
};
vector<Option> choices[depth];
int best[6][1<<depth];
bool variable[depth][6];
int allowed;
long long large, pruned;

int build(int i, int t, int d, int a, uint64_t z) {
    if (t == d) {
        Table values;
        for (int j=0; j<16; ++j) {
            int x=vertex[0][j], v=int(z>>(4*j)&15)-1;
            int w=(H[x]+H[x^(1<<i)])/2;
            values[2*j]=v+w;
            values[2*j+1]=v-w;
        }
        nth_element(values.begin(),values.begin()+16,values.end());
        int r=0;
        for (int j=0; j<16; ++j) r+=values[j+16]-values[j];
        return best[i][a]=r;
    }
    uint64_t first=choices[t][0].changes[i];
    if (!variable[t][i]) return build(i,t+1,d,a,z+first);
    assert(2*a+1<(1<<depth));
    return best[i][a]=min(build(i,t+1,d,2*a,z+first),
                          build(i,t+1,d,2*a+1,z+(ones^first)));
}

void restore(int t, int d, int start, const Key &prefix, const Edges &D) {
    int left=allowed;
    for (int i=0; i<6; ++i) left-=best[i][prefix[i]];
    if (left<0) {
        ++pruned;
        return;
    }
    if (t==d) {
        losses(d,D);
        return;
    }
    for (int j=start; j<int(choices[t].size()); ++j) {
        const auto &opt=choices[t][j];
        Edges z;
        Key next=prefix;
        for (int i=0; i<6; ++i) {
            z[i]=D[i]+opt.changes[i];
            if (variable[t][i]) next[i]=2*prefix[i]+opt.bit[i];
        }
        restore(t+1,d,t+1<d && chosen[t+1]==chosen[t] ? j : 0,next,z);
    }
}

template<int limit = R>
bool use(int d) {
    long long size=1;
    int cost_sum=0;
    for (int t=0; t<d; ++t) {
        const auto &g=groups[chosen[t]];
        cost_sum+=atoms[g.first].c;
        if (size<256) size*=g.end-g.first;
    }
    if (size<256) return false;
    ++large;
    allowed=4*(24+limit-cost_sum);
    for (int t=0; t<d; ++t) {
        const auto &g=groups[chosen[t]];
        auto &v=choices[t];
        v.clear();
        fill(begin(variable[t]),end(variable[t]),false);
        for (int j=g.first; j<g.end; ++j) {
            Word f=atoms[j].f;
            Option opt{};
            for (int i=0; i<6; ++i) {
                uint64_t z=endpoint[0][half(f,0)][i]^endpoint[1][half(f,1)][i];
                opt.changes[i]=z;
                if (j!=g.first && z!=v[0].changes[i]) {
                    assert((z^v[0].changes[i])==ones);
                    opt.bit[i]=1;
                    variable[t][i]=true;
                }
            }
            v.push_back(opt);
        }
    }
    for (int i=0; i<6; ++i) build(i,0,d,1,0);
    restore(0,d,0,Key{1,1,1,1,1,1},Edges{});
    return true;
}
} // namespace Spread
