// Exact full-parity local prime-successor envelope for Erdős 1052 H2.
// Standard C++17, deterministic least-prime-factor sieve, NO probabilistic primality.
//
// For each prime p!=2,5, recursively factor p+1 and require:
//   * every odd prime child q!=5 is itself eligible;
//   * each such child has exponent exactly 1 in p+1;
//   * the transitive descendant tree has no duplicated odd prime.
// This is NECESSARY for any actual support P under the original
// squarefree successor identity, for every parity of a and e.
//
// Parent FiveSupport.no_pair_bad proves at most ONE supported
// p with p%3==2, irrespective of the exponent parity.
// Hence |P cap [1,B]| <= (#eligible p==3 or p%3==1)+1.
//
// All counts are computational finite certificates, not Lean-kernel
// acceptance and certainly not the full H2 upper bound.
#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
using namespace std;

int main(int argc, char** argv) {
  int N=argc>1 ? atoi(argv[1]) : 1000000;
  if(N<3 || N>10000000) return 2;
  vector<int> spf(N+2,0), primes;
  primes.reserve(N/10);
  for(int i=2;i<=N+1;i++){
    if(!spf[i]){spf[i]=i;primes.push_back(i);}
    for(int p:primes){
      if((long long)i*p>N+1 || p>spf[i]) break;
      spf[i*p]=p;
    }
  }
  vector<unsigned char> eligible(N+2,0);
  vector<int> seen(N+2,0),stack;
  stack.reserve(2000);
  int stamp=0,eligible_count=0,good=0,bad=0,max_visits=0;
  for(int p=3;p<=N;p+=2){
    if(spf[p]!=p || p==5) continue;
    ++stamp;
    stack.clear();
    stack.push_back(p);
    seen[p]=stamp;
    bool valid=true;int visited=0;
    while(!stack.empty() && valid){
      int x=stack.back();stack.pop_back();visited++;
      int t=x+1;
      while(t>1){
        int q=spf[t],k=0;
        do{t/=q;k++;}while(t%q==0);
        if(q==2 || q==5) continue;
        if(k>1 || !eligible[q] || seen[q]==stamp){
          valid=false;break;
        }
        seen[q]=stamp;
        stack.push_back(q);
      }
    }
    if(valid){
      eligible[p]=1;eligible_count++;
      if(p==3 || p%3==1)good++;else bad++;
      if(visited>max_visits)max_visits=visited;
    }
  }
  cout<<"BOUND="<<N<<" ELIGIBLE="<<eligible_count
      <<" GOOD="<<good<<" BAD="<<bad
      <<" MAX_VISITS="<<max_visits
      <<" UNIFORM_SMALL_PRIME_CAPACITY="<<(good+1)<<"\n";
  if(N==1000000 && !(eligible_count==7399 && good==6005 && bad==1394))
    return 1;
  if(N==10000000 && !(eligible_count==31420 && good==26080 && bad==5340))
    return 1;
  cout<<"EXACT_FULL_PARITY_SUCCESSOR_ENVELOPE_ACCEPTED\n";
  return 0;
}
