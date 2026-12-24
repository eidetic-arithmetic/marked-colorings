// Three layers on six points. Compile with -O3 and assertions enabled.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;

int main(){
#ifdef NDEBUG
#error assertions required
#endif
    auto pc=[](int x){return __builtin_popcount(unsigned(x));};
    vector<int> triples;
    for(int i=0;i<64;++i) if(pc(i)==3) triples.push_back(i);
    constexpr int N=1<<20;
    vector<int> shadow(N),reverseMask(N);
    for(int m=1;m<N;++m){
        int k=__builtin_ctz(unsigned(m)),prev=m&(m-1);
        assert((triples[k]^triples[19-k])==63);
        reverseMask[m]=reverseMask[prev]|(1<<(19-k));
        if(prev) shadow[m]=shadow[prev]|shadow[1<<k];
        else{
            int p=0;
            for(int j=0;j<64;++j) if(pc(j)==2){
                if(!(triples[k]&j)) shadow[m]|=1<<p;
                ++p;
            }
        }
    }
    long long tests=0;
    int minScore=40;
    for(int X=1;X<N;++X){
        int missing=20-pc(X);
        if(missing>=12)continue; // e <= missing/2
        int empty=10-pc(X|reverseMask[X])/2;
        int both=pc(X&reverseMask[X])/2;
        int top=1<<(31-__builtin_clz(unsigned(X)));
        // Put the last occupied position in red.
        for(int R=X;R>=top;R=(R-1)&X){
            int B=X^R;
            int same=both-pc(R&reverseMask[B]);
            int mixed=pc(shadow[R]&shadow[B]);
            int score=2*(missing+mixed+same)-empty;
            minScore=min(score,minScore);
            ++tests;
        }
    }
    cout<<tests<<" tests, minimum "<<minScore<<endl;
    assert(minScore==18);
}
