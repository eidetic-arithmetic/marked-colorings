#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <cstdlib>
using namespace std;

// Untrusted converter: derive explicit unit hints from original DRUP.
// Each hint is independently checked by Lean RUP.lean.
struct Checker {
  int n, stamp=0;
  vector<vector<int>> clauses, occurs;
  vector<int> seen, value, units, queue;
  vector<pair<int,int>> hints; int last=-1;
  explicit Checker(int n):n(n),occurs(2*n),seen(n+1),value(n+1){}
  int ix(int l) const {return 2*(abs(l)-1)+(l<0);}
  void add(const vector<int>& c) {
    int id=clauses.size(); clauses.push_back(c);
    for(int l:c) occurs[ix(l)].push_back(id);
    if(c.size()==1) units.push_back(id);
  }
  int state(int l) const {
    int v=abs(l); if(seen[v]!=stamp)return 0;
    return (l>0?value[v]:-value[v]);
  }
  bool put(int l) {
    int v=abs(l),s=(l>0?1:-1);
    if(seen[v]==stamp)return value[v]==s;
    seen[v]=stamp;value[v]=s;queue.push_back(l);return true;
  }
  bool rup(const vector<int>& c) {
    ++stamp;queue.clear();hints.clear();last=-1;
    for(int l:c)if(!put(-l))return false;
    for(int id:units){
      int l=clauses[id][0];
      if(state(l)<0){last=id;return true;}
      if(state(l)==0){hints.emplace_back(id,l);put(l);}
    }
    for(size_t qi=0;qi<queue.size();++qi){
      int falsified=-queue[qi];
      for(int id:occurs[ix(falsified)]){
        int free_count=0,last=0;bool satisfied=false;
        for(int l:clauses[id]){
          int s=state(l);
          if(s>0){satisfied=true;break;}
          if(s==0){last=l;if(++free_count>=2)break;}
        }
        if(satisfied||free_count>=2)continue;
        if(free_count==0){this->last=id;return true;}
        hints.emplace_back(id,last);
        if(!put(last))return false;
      }
    }
    return false;
  }
};

int main(int argc,char**argv){
  if(argc!=3){cerr<<"Usage: checker formula.cnf proof.drup\n";return 2;}
  ifstream in(argv[1]);string line,tag;int nv=0,nc=0;
  vector<vector<int>> input;
  while(getline(in,line)){
    if(line.empty()||line[0]=='c')continue;
    istringstream s(line);
    if(line[0]=='p'){string p,fmt;s>>p>>fmt>>nv>>nc;if(fmt!="cnf")return 3;continue;}
    vector<int> c;int l;bool ended=false;
    while(s>>l){if(l==0){ended=true;break;}if(!nv||abs(l)>nv)return 4;c.push_back(l);}
    if(!ended)return 5; input.push_back(c);
  }
  if((int)input.size()!=nc)return 6;
  Checker checker(nv);for(auto&c:input)checker.add(c);
  ifstream proof(argv[2]);int adds=0,deletes=0,ln=0;bool ended=false;
  while(getline(proof,line)){
    ++ln;if(line.empty()||line[0]=='c')continue;
    bool deletion=line[0]=='d';istringstream s(deletion?line.substr(1):line);
    vector<int> c;int l;bool zero=false;
    while(s>>l){if(l==0){zero=true;break;}if(abs(l)>nv)return 7;c.push_back(l);}
    if(!zero)return 8;
    if(deletion){++deletes;continue;}
    if(!checker.rup(c)){cerr<<"RUP rejected at proof line "<<ln<<"\n";return 9;}
    cout<<c.size();for(int l:c)cout<<" "<<l;
    cout<<" "<<checker.hints.size();
    for(auto [id,l]:checker.hints)cout<<" "<<id<<" "<<l;
    cout<<" "<<checker.last<<"\n";
    ++adds;checker.add(c);
    if(c.empty()){ended=true;break;}
  }
  if(!ended){cerr<<"No verified empty clause\n";return 10;}
  cerr<<"VERIFIED UNSAT: "<<nv<<" variables; "<<nc<<" input clauses; "
      <<adds<<" RUP additions; "<<deletes<<" ignored deletions; final empty clause\n";
}
