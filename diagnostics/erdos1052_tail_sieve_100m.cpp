// Complete deterministic local prime-successor sieve for Erdős 1052 H2.
// C++17; exact least-prime-factor and DFS collision tests, no probabilistic
// primality. Runs on N<=100,000,000 with ~900 MB peak RAM.
// Actual P under the original unitary-perfect squarefree-odd-support balance:
// every supported p is individually locally eligible; at most one supported
// p has p%3==2 (FiveSupport.no_pair_bad, already proved upstream).
// Therefore |P cap [1,N]| <= eligible_{3 or 1(mod3)} + 1.
//
// This computational count is NOT the original H2 upper bound on a.
#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
using namespace std;
int main(int argc,char**argv){
  int N=argc>1?atoi(argv[1]):1000000;
  if(N<3||N>100000000) return 2;
  vector<int> spf(N+2,0),primes;
  primes.reserve(N/10);
  for(int i=2;i<=N+1;i++){
    if(!spf[i]){spf[i]=i;primes.push_back(i);}
    for(int p:primes){
      if((long long)i*p>N+1||p>spf[i])break;
      spf[i*p]=p;
    }
  }
  vector<unsigned char> ok(N+2,0);
  vector<int> seen(N+2,0),stack;
  stack.reserve(2000);
  int stamp=0, total=0, good=0,bad=0,max_visits=0;
  for(int p=3;p<=N;p+=2){
    if(spf[p]!=p||p==5)continue;
    ++stamp; stack.clear();stack.push_back(p);seen[p]=stamp;
    bool valid=true;int visits=0;
    while(!stack.empty()&&valid){
      int x=stack.back();stack.pop_back();visits++;
      int t=x+1;
      while(t>1){
        int q=spf[t],k=0;
        do{t/=q;k++;}while(t%q==0);
        if(q==2||q==5)continue;
        if(k>1||!ok[q]||seen[q]==stamp){valid=false;break;}
        seen[q]=stamp;stack.push_back(q);
      }
    }
    if(valid){
      ok[p]=1;total++;
      if(p==3||p%3==1)good++;else bad++;
      if(visits>max_visits)max_visits=visits;
    }
  }
  cout<<"BOUND="<<N<<" ELIGIBLE="<<total<<" GOOD="<<good
      <<" BAD="<<bad<<" CAPACITY="<<good+1
      <<" MAX_VISITS="<<max_visits<<"\n";
  if(N==1000000 && !(total==7399&&good==6005&&bad==1394))return 1;
  if(N==10000000 && !(total==31420&&good==26080&&bad==5340))return 1;
  if(N==100000000 && !(total==130505&&good==110860&&bad==19645))return 1;
  cout<<"ERDOS1052_EXACT_FULL_PARITY_100M_LOCAL_ENVELOPE_ACCEPTED\n";
  return 0;
}
