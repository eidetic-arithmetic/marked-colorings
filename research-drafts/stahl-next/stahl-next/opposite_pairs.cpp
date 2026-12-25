#include "matching_pools.hpp"
int main(){
 array<int,12> mate{};pairings(4095,mate);
 for(int i=1;i<4096;i++){
 if(__builtin_popcount(i)==4)fours.push_back(i);
 if(__builtin_popcount(i)==5)fives.push_back(i);}
 for(int y:{12,28}){
 vector<Row> states{{3,y}};
 for(int t=0;t<=3;t++){
 vector<Row> next;int worst=100;
 for(auto a:states){
 Row b(a.begin()+2,a.end());
 auto p=split(b);
 while(worst>=0&&!works(p,3,y,worst)){worst--;}
 if(t<3) for(int x:fours)if((t==0||x>=a.back())&&first_in_cells(a,x)){
 a.push_back(x);next.push_back(a);a.pop_back();}
 }
 const int bounds[2][4]={{17,12,7,2},{21,15,9,7}}; if(worst<bounds[y==28][t])return 1;
 cout<<y<<" "<<t<<" "<<states.size()<<" "<<worst<<endl;
 states=move(next);
 }}
}
