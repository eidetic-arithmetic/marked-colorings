#include <algorithm>
#include <iostream>
#include <vector>
using namespace std;
using V=vector<int>;
long long leaves;
int best;
void test(V v, V rows, int r, int z, int i) {
 if(i<(int)rows.size()){
  int k=3-__builtin_popcount(rows[i]);
  for(int a=0;a<r;a++) if(!a||v[a]!=v[a-1])
   for(int b=a+1;b<=(k>=2?r-1:a+1);b++) if(b==a+1||v[b]!=v[b-1])
    for(int c=b+1;c<=(k==3?r-1:b+1);c++) if(c==b+1||v[c]!=v[c-1]){
     V x=v;
     x[a]|=1<<i;
     if(k>=2)x[b]|=1<<i;
     if(k==3)x[c]|=1<<i;
     for(int j=r;j<(int)v.size();j++)if(rows[i]>>(j-r)&1)x[j]|=1<<i;
     sort(x.begin(),x.begin()+r);
     test(x,rows,r,z,i+1);
    }
  return;
 }
 leaves++;
 int loss=0;
 int n=v.size();
 for(int a=n-1;a>=4;a--)for(int b=a-1;b>=3;b--)for(int c=b-1;c>=2;c--)
 for(int d=c-1;d>=1;d--)for(int e=d-1;e>=0;e--){
  int once=0,twice=0;
  for(int x:{v[a],v[b],v[c],v[d],v[e]}){twice|=once&x;once|=x;}
  loss+=max(0,1+(1+z)*(a==r)-__builtin_popcount(twice));
  if(loss>=best)return;
 }
 best=loss;
}
void run(int n,int z,int a,int b){
 int r=n-1;
 V rows(a,0);
 rows.insert(rows.end(),b,1);
 leaves=0;best=105;
 test(V(n),rows,r,z,0);
 cout<<n<<" "<<z<<" "<<a<<" "<<b<<" "<<leaves<<" "<<best<<endl;
 if(best<105)exit(1);
}
int main(){
 run(13,0,2,3);
 for(int n=12;n<=14;n++)run(n,1,n-11,4);
}
