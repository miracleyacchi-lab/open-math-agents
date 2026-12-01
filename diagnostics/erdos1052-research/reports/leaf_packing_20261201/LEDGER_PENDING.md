## 自動研究追記候補（2026-12-01 JST）：小さい葉の一意供給による円分予算制約

対象は原H2 `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`。着手時・終了時の全文取得はHTTP429。台帳head commit `8a3201b9070bbc8e295bf13d97077ed24ef1b1a5` の§17差分取得成功（R2公開・当時の検査/提出保留）。親PR#42923、R2 commit/修正branchは今回再取得失敗。別会話の検索では修正版`1a2101e`のローカル全体検査accepted、公式PR/CI未提出との報告を回収。正確な修正版SHA・原ログは未取得。任意倍率一本鎖の無理性報告（7モジュール・32宣言）も照合。新たな形式検証数には加算しない。既存完全森・一意供給・K25一様尾部・直前のペア円分予算を使用。アクセス不能な最新研究との重複は未排除。既存台帳を古いblobで更新せず、過去6件の追記候補をprior_pendingに保持。

**M（全奇偶枝の円分群の小葉占有）**：正a,eのExactBalanceを仮定し、通常素数Pの二源完全森。指数を2^t u (u奇数)に分解し、底B=2^(2^t)又は5^(2^t)。g>1, gcd(d,g)=1、d,g奇数の円分群 ∏_(c|g)Φ_(2dc)(B)=Φ_(2d)(B^g)。全約数のunitary divisor grouping又は平方自由約数だけを選ぶ。群正規化R、x=B^(g d/rad(d))について1−1/x<R<x/(x−1)。群積F=N/R、N=p^C b^z、(p,b)=(5,2)又は(2,5)、Cは相手側付値費用、z整数。五進群はC>=τ(g)。二進群の零費用は高々6個：正符号構成packetが存在し、零費用なら正符号R<=9/5よりF>=10/9、7個は総積<2と矛盾。a偶数なら高々1、e奇数ならF(D2)<3/2により0個。これは二進偶数eも含む。

1<=C<=w、x>=2(p^w+1)なら先行gap F>1+1/(2p^w)。K25のeps(m)=[4(m+1)^2+8]/2^mよりeps(m)<gapなら群に葉<=2^mが必須（葉がすべてcutoff超なら全頂点も超、F(group)−1<=全tail）。葉+1=2^h5^t、h>=1,t>=0、h+2t<=m。相異なる群は葉共有不可、従って正の安価群数<=floor((m+1)^2/4)。m=3w+12（二進）、2w+10（五進）で厳密尾部gap成立（初期値と比の帰納）、**安価群数<=64w^2**。L,Kの追加上界なし。群のx閾値を必ず保持。

**M（Matveevによる対数二次cap）**：Matveev 2000, DOI 10.1070/IM2000v064n06ABEH000314、乗法形式はJNT DOI 10.1016/j.jnt.2020.05.005 Theorem2.1を照合。1<=C<=w、N>1/2、z<0なら|z|<3w+1。t=2,D=1,A2=1,A5=2,B0=4(w+1)で定数<2e9。z>=0は自明。v=ceil(log2(w+1)), s=4e9(v+3), lambda=2^(-s) とすると |N−1|>lambda。x>=2^(s+2)ならN<1不可、F>1+lambda/2。m=2s+16でeps<lambda/2、よって **正安価群数<=(s+9)^2=O((log w)^2)**。外部定理は紙上使用のみ。形式化・新公理追加なし。

k=ω(u)>=4, r=ceil(k/floor(log2(k+1)))、gは最大r個の相異なる素因数の積、g>=2^k、平方自由群N=2^(k−r)。N_+=max(0,N−z0)、z0=6（二進一般）、0（奇数e二進又は五進）。h=floor(sqrt(N_+)/(8e9))−3>=1ならw=2^h−1、s<=sqrt(N_+)/2、cap<=N_+/2、x閾値成立、総費用>=ceil(N_+/2)2^h。r/k→0ゆえ相異なる奇素因数の個数k_a,k_eが大きい列で **k_a<=(2+o(1))log2 log2 e, k_e<=(2+o(1))log2 log2(a+1)**。単なる有限指数探索ではないが反対指数の下界であって絶対a上界ではない。初等capだけでも費用Ω(2^(3(k−r)/2))。奇数e二進で任意q>3のq^m|u：既知の強制メルセンヌ葉（core q^j>1, q^j=1 mod3）から少なくともfloor((m−1)/2)個の正費用個別packetを抽出。五進は任意奇素数qのd=q^j全m packetが正費用。x閾値に不適格な初期O(log m)を除き同様にw=2^Ω(sqrt m)を使用、m=O((log e)^2)又はO((log(a+1))^2)。qの大きさは抑えていない。

**C（実行・独立検証）**：各pに対してw=1..4096、T_C=p^C/b^floor(log_b p^C)、lambda_w=min_{C<=w}(T_C−1,1−T_C/b)、x>=ceil(4/lambda_w)、最小mでeps<lambda_w/2。葉2^h5^t−1<=2^mを全列挙し通常素数を厳密判定、費用上限t<=w又はh<=w・奇数eの二進3除外、総積Bernoulli上界も併用。8192行、57群最適化表、16素数冪表を独立再構成し `INDEPENDENT_LEAF_PACKING_ACCEPTED`。試し割り篩上限11585、最大m=27,25。1500整数不等式・28円分群恒等式も検査。再実行JSONバイト一致。w=4096で二進x>=62773、正安価群<=35（奇数eなら34）；五進x>=24556、<=34。奇数e二進k=8,9,10の費用下界393100,917516,1966348（旧10122,28810,86762）。五進k=10でY+1>=1967608。q=7,m=1000の対象部分packetでX>=3958133、Y+1>=3962847。いずれも必要条件。実行 `python audit.py > result.json; python independent.py result.json; python audit.py > result_repeat.json; cmp result.json result_repeat.json`。

audit.py SHA256 fc33041922f156d2a6f2c5c95fa1239051d770a939b0fd87d3ceac06ae97870b
independent.py SHA256 6631537968d26dcbb2b747aae955519ea6de2652cc0c1fd224a670da5d8d0b49
result.json SHA256 b5db2b2f0941f33ed45782938bec0954f125bc2c58c6c41cb61d73809c365f4a
README.md SHA256 5f48ebe9931a2ce7fe0e3baf4f667effeb3db21437e6d7ea0c48dfa5d155aa16

**P**：Erdos1052LeafPacking.lean 4算術/集合候補（SHA256 c61e0d24379f113c16584a2ecd19a541b864a9a938b6b796ad5a27088ee021ec）。Lean/lakeなし、コンパイル・公理監査なし、形式検証数増加0。原H2、R2子命題、一般L5>=3は未証明。L5=2はoddpart(e)が素数となるので今回の多群評価では未処理。次は小さい固定kの大素因数逃避と両源の小葉占有の衝突に集中する。GitHub保存はreadbackで確認できた場合に限り公開扱い。公式提出/担当変更/beat/noteなし。
