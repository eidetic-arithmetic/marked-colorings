#include "matching_pools.hpp"
int main(){
 array<int,12> mate{}; pairings(4095,mate);
 for(int i=1;i<4096;i++){
  if(__builtin_popcount(i)==4)fours.push_back(i);
  if(__builtin_popcount(i)==5)fives.push_back(i);
 }
 vector<Row> states(1);
 for(int t=1;t<=7;t++){
  vector<Row> next;
  int cnt=0,bad=0,fail=0;
  for(auto a:states){
   Pools p=split(a);
   for(int x:fours){
    if((!a.empty()&&x<a.back())||!first_in_cells(a,x))continue;
    a.push_back(x);
    if(t==7 || canonical(a)==a){
     cnt++;
     if(t==6 || (p[0]&~retained[x]).none()){
      bad++;
      if(!works(split(a),0,0,t==6?10:7)){fail++;if(fail<5){for(int z:a)cout<<z<<" ";cout<<endl;}}
     }
     if(t<7)next.push_back(a);
    }
    a.pop_back();
   }
  }
  cout<<t<<" "<<cnt<<" "<<bad<<" "<<fail<<endl;
  if(fail)return 1; states=move(next);
 }
}
