// Feed the orbits from nine_orbits.py. Do not compile with NDEBUG.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
constexpr U all=(1ULL<<35)-1;
int pc(U x){return __builtin_popcountll(x);}
int id(U x){return __builtin_ctzll(x);}
#define FORE(k,X) for(U k=(X);k;k&=k-1)
int tri[35],pairmask[21],reps,checks,survive[34];
U nb[35],side[21],avoid[35],inside[35];
struct Test {
    U A,B,Z,none,allOpen;
    int L,h,limit,profit[10]={};
    U names[17],common=all;
    bool tight=true;
    U openPairs(U D){
        U open=0;
        for(int i=0;i<21;i++)
            if((side[i]&A&~D)&&(side[i]&B&~D))open|=1ULL<<i;
        return open;
    }
    void visit(U left,U D,int d){
        U open=openPairs(D),q[1<<16];
        q[0]=0;
        for(int i=1;i<(1<<h);i++){
            q[i]=q[i&(i-1)]|(avoid[names[id(i)]]&open);
            int k=pc(q[i]),p=pc(i)-k;
            if(k+d>limit || p<=0)continue;
            profit[k+d]=max(profit[k+d],p);
            if(L==29){
                U G=0;
                FORE(r,i)G|=1ULL<<names[id(r)];
                common&=G;
            }
            if(L==27){
                int forced=0;
                FORE(r,D){
                    int t=id(r);
                    if((inside[t]&allOpen)&&(avoid[t]&open&~q[i]))forced++;
                }
                tight &= k+d==limit && p==1 && forced>k;
            }
        }
        if(d==limit)return;
        while(left){
            U x=left&-left;left-=x;
            visit(left,D|x,d+1);
        }
    }
    void run(U X,U Y,U a,U b,int baseline){
        A=X;B=Y;Z=all^(A|B);none=Z&~(a|b);
        L=baseline;limit=33-L;h=0;
        assert(limit>=0 && limit<=6);
        FORE(r,Z)names[h++]=id(r);
        assert(h<=16);
        allOpen=openPairs(0);
        visit(A|B,0,0);
        int best=0;
        for(int i=0;i<=limit;i++)for(int j=0;i+j<=limit;j++)
            for(int k=0;i+j+k<=limit;k++)
                best=max(best,profit[i]+profit[j]+profit[k]);
        if(best+pc(none)<L-26)return;
        survive[L]++;
        assert(!none);
        if(L==29){
            assert(best==3 && *max_element(profit,profit+limit+1)==1);
            assert(common&Z&~(a&b));
        }else{
            assert(L==27 && best==1 && tight);
        }
    }
};
void gen(U A,U B,U a,U b,U left,int cap,int need){
    if(need<=0){
        int L=2*(35-pc(A)-pc(B))+pc(a&b);
        assert(L>=27);
        if(L<=33){
            ++checks;
            Test t;
            t.run(A,B,a,b,L);
        }
    }
    if(!cap)return;
    while(left&&pc(left)>=need){
        U x=left&-left;left-=x;
        gen(A,B|x,a,b|nb[id(x)],left&~nb[id(x)],cap-1,need-1);
    }
}
int main(){
#ifdef NDEBUG
#error assertions required
#endif
    int t=0;
    for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++)
        tri[t++]=(1<<i)|(1<<j)|(1<<k);
    t=0;
    for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)pairmask[t++]=(1<<i)|(1<<j);
    for(int i=0;i<35;i++){
        for(int j=0;j<35;j++)if(!(tri[i]&tri[j]))nb[i]|=1ULL<<j;
        for(int j=0;j<21;j++){
            if(!(tri[i]&pairmask[j])){
                avoid[i]|=1ULL<<j;
                side[j]|=1ULL<<i;
            }
            if(!(pairmask[j]&~tri[i]))inside[i]|=1ULL<<j;
        }
    }
    U A;
    while(cin>>A){
        assert(A<=all);
        reps++;
        if(pc(A)<10)continue;
        U a=0;FORE(r,A)a|=nb[id(r)];
        assert(!(A&a));
        gen(A,0,a,0,all^A,pc(A),19-pc(A));
    }
    cout<<reps<<" orbits, "<<checks<<" tests, "<<survive[27]<<" + "<<survive[29]<<" final cases"<<endl;
    assert(reps==530 && survive[27]==5 && survive[29]==4);
}
