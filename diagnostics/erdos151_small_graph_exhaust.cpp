#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

/*
  Exact exhaustion of ALL labelled simple graphs with 0 <= n <= 7.
  Tests the Erdős 151 inequality tau(G) <= n - H(n), with H(n) the
  minimum independence number among triangle-free graphs on n vertices.

  Clique transversal tau(G) hits all maximal cliques of size >= 2.
  Equivalent: n-tau(G) is the largest vertex subset containing none
  of those maximal cliques. No assumptions about G being K4-free.
  Finite evidence ONLY; does not prove n >= 8.
*/
int main(int argc, char** argv) {
  int maximum = (argc > 1) ? std::stoi(argv[1]) : 7;
  if (maximum < 0 || maximum > 7) return 2;
  constexpr int expectedH[] = {0,1,1,2,2,2,3,3};
  constexpr std::uint64_t expectedK4[] =
      {1,1,2,8,63,958,27626,1486597};
  for (int n = 0; n <= maximum; ++n) {
    std::vector<std::pair<int,int>> edges;
    for (int i=0;i<n;++i)
      for (int j=i+1;j<n;++j) edges.emplace_back(i,j);
    const std::uint64_t graphs = 1ULL << edges.size();
    const int size = 1<<n, all = size-1;
    std::vector<int> order(size);
    std::iota(order.begin(),order.end(),0);
    std::sort(order.begin(),order.end(),[](int a,int b) {
      int pa=__builtin_popcount((unsigned)a);
      int pb=__builtin_popcount((unsigned)b);
      return pa==pb ? a>b : pa>pb;
    });

    int H=n, minimumSafe=n;
    std::uint64_t triangleFree=0, k4Free=0;
    std::vector<std::pair<unsigned char,bool>> evaluated;
    evaluated.reserve(graphs);
    for (std::uint64_t code=0;code<graphs;++code) {
      int adjacency[7]={};
      for(unsigned bit=0;bit<edges.size();++bit) {
        if((code>>bit)&1) {
          auto [i,j]=edges[bit];
          adjacency[i] |= 1<<j;
          adjacency[j] |= 1<<i;
        }
      }
      bool clique[128]={},independent[128]={};
      int common[128]={};
      clique[0]=independent[0]=true; common[0]=all;
      bool triangle=false,k4=false; int alpha=0;
      int maximal[128]={}, numMaximal=0;
      for(int mask=1;mask<size;++mask) {
        int v=__builtin_ctz((unsigned)mask);
        int rem=mask&(mask-1);
        clique[mask]=clique[rem] && ((adjacency[v]&rem)==rem);
        independent[mask]=independent[rem] && ((adjacency[v]&rem)==0);
        common[mask]=common[rem]&adjacency[v];
        int count=__builtin_popcount((unsigned)mask);
        if(independent[mask])alpha=std::max(alpha,count);
        if(clique[mask] && count==3)triangle=true;
        if(clique[mask] && count==4)k4=true;
        if(clique[mask] && count>=2 && common[mask]==0)
          maximal[numMaximal++]=mask;
      }
      if(!triangle) {++triangleFree;H=std::min(H,alpha);}
      if(!k4)++k4Free;
      int maxSafe=0;
      for(int mask:order) {
        bool safe=true;
        for(int j=0;j<numMaximal;++j)
          if((mask&maximal[j])==maximal[j]){safe=false;break;}
        if(safe){maxSafe=__builtin_popcount((unsigned)mask);break;}
      }
      minimumSafe=std::min(minimumSafe,maxSafe);
      evaluated.emplace_back((unsigned char)maxSafe,!k4);
    }
    std::uint64_t violations=0,k4Violations=0;
    for(auto [maxSafe,isK4Free]:evaluated) {
      if(maxSafe < H) {
        ++violations;
        if(isK4Free) ++k4Violations;
      }
    }
    std::cout << "n="<<n<<" graphs="<<graphs
              <<" triangle_free="<<triangleFree<<" K4_free="<<k4Free
              <<" H="<<H<<" min(n-tau)="<<minimumSafe
              <<" violations="<<violations
              <<" K4_violations="<<k4Violations<<"\n";
    if(H != expectedH[n] || k4Free!=expectedK4[n]
       || violations!=0 || k4Violations!=0) return 1;
  }
  return 0;
}
