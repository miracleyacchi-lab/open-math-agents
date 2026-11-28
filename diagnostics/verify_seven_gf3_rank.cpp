// Exact SIMD-friendly GF(3) Gaussian elimination for rank-seven square tensors.
// No floating point and no libraries beyond the C++17 standard library.
// Input: a m r; for each t, its x_t (a values), y_t (m), z_t (m).
// Values are 0,1,2 in GF(3). We verify full row rank of the tangent map.
#include <bits/stdc++.h>
using namespace std;
using U = uint64_t;
static constexpr U NIBBLE_MASK = 0x1111111111111111ULL;

// Each 4-bit nibble represents one GF(3) element (0,1,2).
// Their sum is at most 4, so ordinary addition cannot carry between nibbles.
inline U add3(U a, U b) {
  U s = a+b;
  U b0=s&NIBBLE_MASK, b1=(s>>1)&NIBBLE_MASK, b2=(s>>2)&NIBBLE_MASK;
  U carry=b2|(b1&b0); // 3 or 4: subtract 3 in each affected nibble
  return s-3*carry;
}
inline U mul3(U x, int c) {
  if(c==0) return 0;
  if(c==1) return x;
  if(c==2) return add3(x,x);
  throw runtime_error("not in GF(3)");
}

struct Pivot { vector<U> mult[3]; };
int main() {
  ios::sync_with_stdio(false);cin.tie(nullptr);
  for(int a=0;a<3;a++) for(int b=0;b<3;b++) {
    U x=0,y=0;
    for(int q=0;q<16;q++){x|=U(a)<<(4*q);y|=U(b)<<(4*q);}
    U z=add3(x,y);
    for(int q=0;q<16;q++) if(((z>>(4*q))&15)!=U((a+b)%3))
      return cerr<<"GF3_ADD_SELFTEST_FAILED\n",2;
    for(int c=0;c<3;c++) {
      z=mul3(x,c);
      for(int q=0;q<16;q++) if(((z>>(4*q))&15)!=U((a*c)%3))
        return cerr<<"GF3_MUL_SELFTEST_FAILED\n",3;
    }
  }
  int a,m,r; cin>>a>>m>>r;
  if(!cin || a!=7 || !((m==28&&r==90)||(m==29&&r==94))) return 4;
  vector<vector<int>> X(r,vector<int>(a)),Y(r,vector<int>(m)),Z(r,vector<int>(m));
  for(int t=0;t<r;t++){
    for(int& v:X[t])cin>>v;
    for(int& v:Y[t])cin>>v;
    for(int& v:Z[t])cin>>v;
  }
  if(!cin) return 5;
  for(auto* data:{&X,&Y,&Z})
    for(const auto& row:*data) for(int v:row)
      if(v<0||v>2) return 6;

  const int ROWS=a*m*m,COLS=r*(a+2*m),WORDS=(ROWS+15)/16;
  vector<unique_ptr<Pivot>> pivot(ROWS);
  vector<U> col(WORDS);
  const int inv[3]={0,1,2};
  int rank=0,processed=0;
  auto insert_column=[&](){
    processed++;
    for(int wi=WORDS-1;wi>=0;wi--){
      while(col[wi]) {
        int slot=(63-__builtin_clzll(col[wi]))/4;
        int k=16*wi+slot;
        int lead=(col[wi]>>(4*slot))&15;
        if(k>=ROWS||lead<1||lead>2) throw runtime_error("invalid GF3 pivot");
        if(!pivot[k]) {
          pivot[k]=make_unique<Pivot>();
          auto& current=*pivot[k];
          vector<U> normalized(wi+1);
          for(int u=0;u<=wi;u++) normalized[u]=mul3(col[u],inv[lead]);
          for(int fac=1;fac<3;fac++){
            current.mult[fac].resize(wi+1);
            for(int u=0;u<=wi;u++) current.mult[fac][u]=mul3(normalized[u],fac);
          }
          rank++;return;
        }
        const auto& subtract=pivot[k]->mult[3-lead];
        for(int u=0;u<=wi;u++)col[u]=add3(col[u],subtract[u]);
      }
    }
  };
  auto clear=[&](){fill(col.begin(),col.end(),0);};
  auto put=[&](int pos,int value){if(value)col[pos/16]|=U(value)<<(4*(pos%16));};
  for(int t=0;t<r;t++) {
    for(int ii=0;ii<a;ii++) {
      clear();
      for(int j=0;j<m;j++)for(int k=0;k<m;k++)
        put((ii*m+j)*m+k,Y[t][j]*Z[t][k]%3);
      insert_column();
    }
    for(int jj=0;jj<m;j++){
      clear();
      for(int i=0;i<a;i++)for(int k=0;k<m;k++)
        put((i*m+jj)*m+k,X[t][i]*Z[t][k]%3);
      insert_column();
    }
    for(int kk=0;kk<m;kk++){
      clear();
      for(int i=0;i<a;i++)for(int j=0;j<m;j++)
        put((i*m+j)*m+kk,X[t][i]*Y[t][j]%3);
      insert_column();
    }
  }
  if(processed!=COLS)return 7;
  cout<<"GF3_EXACT_TANGENT_ROW_RANK="<<rank<<"/"<<ROWS
      <<" COLUMNS="<<COLS<<" FULL="<<(rank==ROWS)<<"\n";
  return rank==ROWS?0:8;
}
