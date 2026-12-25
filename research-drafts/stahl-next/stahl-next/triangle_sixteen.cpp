// Sorted point masks modulo permutations of the t triples. See Sixteen-Triangles.md.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <set>
#include <numeric>
using namespace std;
using V=vector<int>;
V canon(V v,int t){
 V p(t);iota(p.begin(),p.end(),0);
 V z=v;
 do{V y;for(int i:v){int x=0;for(int j=0;j<t;j++)if(i>>j&1)x|=1<<p[j];y.push_back(x);}sort(y.begin(),y.end());z=min(z,y);}while(next_permutation(p.begin(),p.end()));
 return z;
}
int main(){
 set<V> src={{}};
 for(int t=1;t<=6;t++){
 set<V> dst;int N=9+t;
 for(V v:src){
 v.insert(v.begin(),N-v.size(),0);
 for(int i=0;i<N;i++)if(!i||v[i]!=v[i-1])
 for(int j=i+1;j<N;j++)if(j==i+1||v[j]!=v[j-1])
 for(int k=j+1;k<N;k++)if(k==j+1||v[k]!=v[k-1]){
 V x=v;for(int a:{i,j,k})x[a]+=1<<(t-1);
 x.erase(remove(x.begin(),x.end(),0),x.end());dst.insert(canon(x,t));
 }}
 cerr<<t<<" shapes "<<dst.size()<<"\n";src=dst;
 for(int n=11;n<=N;n++){
 int best=100000,count=0;
 for(V v:src){
 if(v.size()>n)continue;
 v.resize(n);
 int base=0;V fee(n);
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++)for(int e=d+1;e<n;e++){
 int once=0,twice=0;for(int x:{a,b,c,d,e}){twice|=once&v[x];once|=v[x];}
 int h=__builtin_popcount(twice);
 base+=h==0;
 if(h<=1)for(int x:{a,b,c,d,e})fee[x]++;
 }
 sort(fee.begin(),fee.end());
 int val=base+accumulate(fee.begin(),fee.begin()+N-n,0);
 best=min(best,val);count+=val<81;
 }
 if(count && n>=12)return 1;
 cout<<t<<" "<<n<<" "<<best<<" "<<count<<endl;
 }
 }}
