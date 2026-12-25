#include "matching_pools.hpp"
int main(){
 array<int,12> mate{};pairings(4095,mate);
 for(int i=1;i<4096;i++){
 if(__builtin_popcount(i)==4)fours.push_back(i);
 if(__builtin_popcount(i)==5)fives.push_back(i);}
 for(int t=0;t<=3;t++){
 vector<Row> states(1);
 for(int i=0;i<3;i++){
   vector<Row> next;
   for(auto a:states)for(int x=1;x<4096;x++){
     if(__builtin_popcount(x)!=2+(i<t)||!first_in_cells(a,x))continue;
     if(i>=t&&any_of(a.begin(),a.end(),[&](int y){return (x&y)!=0;}))continue;
     a.push_back(x);next.push_back(a);a.pop_back();
   }
   states=move(next);
 }
 for(int l=0;l<=2;l++){
 vector<Row> next;int worst=100;
 for(auto a:states){
 Row b(a.begin()+3,a.end());
 auto p=split(b);
 for(auto &e:p)e &= ~retained[a[2]];
 while(worst>=0&&!works(p,a[0],a[1],worst)){worst--;}
 if(l<2) for(int x:fours)if((l==0||x>=a.back())&&first_in_cells(a,x)){
 a.push_back(x);next.push_back(a);a.pop_back();}
 }
 const int budget[4][3]={{12,7,2},{14,9,5},{15,9,5},{12,7,2}};if(worst<budget[t][l])return 1;
 cout<<t<<" "<<l<<" "<<states.size()<<" "<<worst<<endl;
 states=move(next);
 }}
}
