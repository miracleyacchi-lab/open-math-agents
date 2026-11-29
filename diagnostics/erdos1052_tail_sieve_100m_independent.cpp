// Independent exact sieve for Erdős1052 uniform prime-tail research.
// Deliberately uses Eratosthenes factorization, NOT the linear SPF
// construction in erdos1052_tail_sieve_100m.cpp. Descendant collisions
// are recursively checked with an epoch-marked DFS.
// No probabilistic prime tests, no float decisions. C++17.
#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
using namespace std;
static vector<int> spf,mark;
static vector<unsigned char> eligible;
static int tag=0;
static bool dfs(int x){
  if(mark[x]==tag)return false;
  mark[x]=tag;
  int v=x+1;
  while(v>1){
    int p=spf[v],e=0;
    do{v/=p;++e;}while(v%p==0);
    if(p==2||p==5)continue;
    if(e!=1||!eligible[p]||!dfs(p))return false;
  }
  return true;
}
int main(int argc,char**argv){
  const int N=argc>1?atoi(argv[1]):1000000;
  if(N<3||N>100000000)return 2;
  spf.assign(N+2,0);mark.assign(N+2,0);eligible.assign(N+2,0);
  for(long long i=2;i*i<=N+1;i++){
    if(spf[i])continue;
    for(long long j=i*i;j<=N+1;j+=i)
      if(!spf[j])spf[j]=int(i);
  }
  for(int i=2;i<=N+1;i++)if(!spf[i])spf[i]=i;
  int total=0,good=0,bad=0;
  for(int p=3;p<=N;p+=2){
    if(spf[p]!=p||p==5)continue;
    ++tag;
    if(dfs(p)){
      eligible[p]=1;total++;
      if(p==3||p%3==1)good++;else bad++;
    }
  }
  cout<<"INDEPENDENT_BOUND="<<N
      <<" ELIGIBLE="<<total<<" GOOD="<<good<<" BAD="<<bad<<"\n";
  if(N==1000000 && !(total==7399&&good==6005&&bad==1394))return 1;
  if(N==100000000 && !(total==130505&&good==110860&&bad==19645))return 1;
  cout<<"ERDOS1052_INDEPENDENT_100M_LOCAL_ENVELOPE_ACCEPTED\n";
  return 0;
}
