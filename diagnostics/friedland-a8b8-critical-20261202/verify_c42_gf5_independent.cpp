#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv) {
  if(argc<2) return 2;ifstream f(argv[1]);if(!f) return 3;
  const int a=8,b=8,c=42,r=48,mod=5,per=a+b+c;
  vector<vector<int>> X(r,vector<int>(8)),Y(r,vector<int>(8)),Z(r,vector<int>(42));
  for(int t=0;t<r;t++){
    for(int&v:X[t])f>>v;
    for(int&v:Y[t])f>>v;
    for(int&v:Z[t])f>>v;
  }
  if(!f) {cerr<<"input truncated"<<endl;return 4;}
  // row order (k,j,i), column group order (dz,dv,du): independent of search.
  int n=a*b*c, nc=r*per;
  vector<vector<uint8_t>> A(n,vector<uint8_t>(nc));
  for(int k=0;k<c;k++)for(int j=0;j<b;j++)for(int i=0;i<a;i++){
    auto &row=A[(k*b+j)*a+i];
    for(int t=0;t<r;t++){
      int off=t*per;
      row[off+k]=X[t][i]*Y[t][j]%mod;
      row[off+c+j]=X[t][i]*Z[t][k]%mod;
      row[off+c+b+i]=Y[t][j]*Z[t][k]%mod;
    }
  }
  int rank=0;int inv[]={0,1,3,2,4};
  unsigned char table[5][5][5];
  for(int q=0;q<5;q++)for(int v=0;v<5;v++)for(int u=0;u<5;u++)table[q][v][u]=(v+5-q*u%5)%5;
  for(int col=0;col<nc && rank<n;col++){
    int pivot=rank;
    while(pivot<n && !A[pivot][col])pivot++;
    if(pivot==n)continue;
    if(pivot!=rank)swap(A[pivot],A[rank]);
    int q=inv[A[rank][col]];
    for(int k=col;k<nc;k++) A[rank][k]=A[rank][k]*q%5;
    for(int i=rank+1;i<n;i++){
      int v=A[i][col];if(!v)continue;
      A[i][col]=0;
      auto &P=A[rank], &R=A[i];
      for(int k=col+1;k<nc;k++)R[k]=table[v][R[k]][P[k]];
    }
    rank++;
  }
  cout<<"GF5_8_8_42_INDEPENDENT_FORWARD_RANK "<<rank<<" / "<<n<<" columns="<<nc<<endl;
  if(rank!=n)return 1;
}