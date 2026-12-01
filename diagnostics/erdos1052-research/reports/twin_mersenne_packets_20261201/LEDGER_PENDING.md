
## 自動研究追記候補（2026-12-01）：純二進円分成分の双メルセンヌ葉と強制親

対象原H2は変更なし：`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`。最新版台帳取得は開始・終了ともHTTP429、古いblobでは上書きしない。前回取得済みの先端 `8a3201b9070bbc8e295bf13d97077ed24ef1b1a5` §17を参照。今回 `2e097d213e8b7e4447bcde38f84bdfc2da48dc40` のcommit messageを独立取得し、22モジュール72監査宣言、実IsUnitaryPerfectから二源分割・L2>=3,L5>=2,L>=5、圧縮未証明を再確認（ソース全体と原ログの再取得・再ビルドではない）。別チャット報告の修正R2 `1a2101e6...` local accepted、公開記録 `078ab5cfc52c38535e9bb9a0a14c1abdbf241382` は原ログ再取得なし。公式PR受理とはしない。双メルセンヌ葉・平方自由純packetの分類の既存重複は別チャット検索で発見されなかったが、最新台帳全文未取得なので新規性は暫定。旧単独強制葉とGraham boundは再計上しない。

**M（紙上証明、奇数eのみ）**：正a,eのExactBalanceと一意完全供給、既存 a=2s, s奇、二進森D2の全素数>=7,1 mod3。各d|sの Q_d=Phi_(4d)(2) とその全子孫packet P_d。W_d=v5(Q_d)+Σ_Pd v5(p+1), X=ΣW_d≤e。純とはW_d=0（源自身も含む）。c=d/rad(d), x=4^c。μ(rad(d))=+1の純packetはF>3/2となる既存排除。負純packetは F=1/R、L(x)=1+1/x−1/[x²(x−1)]≤F<x/(x−1)。既存の強制葉l1=2x−1を再利用。

任意の分岐で一子を選ぶ経路分割を行うと全頂点を実葉からの互いに素な経路へ分割できる。上向きq=Mp−1、一般M≥2、分岐M≥14、unaryはM=2^h,h奇。全経路積≤(p+1)/(p−1)。新しい法5状態3のtail A(p)=1+1/[7(p−1)]：unaryならh≡3 mod4、q≥8p−1で状態3保存。A(p)−(8p)/(8p−1)A(8p−1)=3(9p−2)/[7(p−1)(4p−1)(8p−1)]>0。分岐ならq≥14p−1から一般tailで同じ上界。l1は2 mod5、初段M=2ならp1=4x−3は状態3。l1の全経路積≤U1=4x/(4x−3)*(1+1/[7(4x−4)])、初段M=2でなければB1=7x/(7x−4)≤U1。

c>1 (x≥64) の負純packetでは、l2=8x−1が葉にないと他のMersenne葉指数は2c+5以上、全他経路積≤1/(1−1/(12x))。U1と合わせL(x)未満、矛盾。よって両Mersenne葉l1,l2が強制され、両指数2c+1,2c+3は素数、c≡2 mod3 (x≥1024)。2c+5は合成指数なので他葉のcap=1/(1−1/(48x))。これとB1、U1、l2の一般cap4x/(4x−1)、l2初段非2のcap32x/(32x−5)を比較するとp1=4x−3,p2=16x−3が各葉の唯一の親として強制。p2で経路が終了する場合のcap16x/(16x−3)でも矛盾する。任意の経路分割で成立するためp2は源根でも分岐頂点の子でもない。さらにunary倍率≥32ならcap 16x/(16x−3)*32p2/(32p2−2)で矛盾。従ってp2のunary親は倍率2または8、32x−7または128x−25。全5個以上の実素数を強制。各不等式は分母正、分子多項式をx=64+yまたは1024+yで展開し全係数正として証明。実計算で6多項式証明書を保存。全称的な経路/森の持上げは紙上、Lean未実行。

**M+C（平方自由純packetの分類）**：任意の同条件純森の実prefix S=P∩[1,1000]、根数r、F_Sに対してF(P)≤F_S*(501/500)^r*(768/767)。前者はprefixから上に延びる経路が根数以下、後者は新規Mersenne葉指数が奇数≥11なのでΣ2^(1−h)≤1/768。無限に大きい素数もこのtailで処理。12適格根の全子閉包と一意供給からF_S<Tの全prefixを列挙。T=5/4では38prefix、最大98500608/78905125 (根823)、T=16/13では34prefix、最大25317121135214592/20661552361328125 (根127,223,487)。両最大<T*959/960。従って全純森の積は[T*959/960,T)に入れない。負平方自由d>3について3∤dならF/Tがj≥5奇数の円分補正積、T=5/4。3|dならd=3v, μ(v)=+1、T=16/13、g(z)=(1+z)/(1+z³)でjと3jを組にする。いずれも下界959/960、最小素因数の負補正が残りの幾何尾部より大きくF/T<1。従って平方自由の純packetはd=3 (Q_3=13, 支持{7,13}) のみ。d=1はQ_1=5で予算1。

**C（完全な有限核排除）**：奇数3≤c≤4095全2047件について、強制される2c+1,2c+3のどちらかの合成指数の真の約数証明1961件、または素数指数でのLucas–Lehmer非零剰余86件。独立検証器は指数篩とMersenne bit-foldを使用。全件受理。これは純予算ゼロのみの排除、cそのものや全H2の排除ではない。証明書、全分岐、6多項式、独立実行ログをローカルに保存。標準LL定理 https://mathworld.wolfram.com/Lucas-LehmerTest.html 。

**M+C系**：E(s)={c|s/rad(s): c>4095, c≡2 mod3}、Z=純packetでc>1の個数。一意葉からZ≤|E(s)|。X≥τ(s)−1_(3|s)−Z≥τ(s)−1_(3|s)−|E(s)|。特にs/rad(s)≤4095やE(s)空ならX≥τ(s)−1_(3|s)。3∤sかつs平方自由ならX≥τ(s)。実際の原H2では既存5∤sとLTEからd>1 packet全てに通常根があり、純c>1は2葉以上なのでL2≥τ(s)−1+Z。加算して **X+L2≥2τ(s)−1−1_(3|s)**。XまたはL2の一様上界ではない。偶数eと少数巨大素因数、L5=2の残余は未解決。

**検証区分**：ローカル `twin_mersenne_packets_20261201.zip` にREADME.md、audit.py、independent.py、result.json、validation.log、Erdos1052TwinMersenne.lean、SHA256SUMS、過去7件の未反映差分。実行 `python audit.py > result.json; python independent.py result.json`。INDEPENDENT_PREFIX_ACCEPTED 12 38 34 / INDEPENDENT_POLYNOMIAL_ACCEPTED 6 / INDEPENDENT_CORE_CERTIFICATES_ACCEPTED 2047。全生成は成功、独立検証も成功、さらに生成の再実行は時間切れにつきbyte-identical repeatは未確認。Lean/lake無し、算術候補4件は未コンパイル・未公理監査、新規checked宣言数0。GitHub公開・台帳統合は成功時だけ記録。原H2、R2 H1/H2未証明、公式beat/note/lease/提出・担当変更なし。次：大核の強制5頂点のさらなる経路制約と、正の予算側の全称上界。
d92d1e89c7ca803b921c7f87de6cd78e3779b4473fe0f2b4ae133722c81122b6  README.md
1031559bad623297d2ec671545fff54ff6c94b98721aa3d1b328c62590316d3e  audit.py
92a702c841f55e5b8bd102c75dfbfaa04d53ca17be93e2e2b2e585843fa448c1  independent.py
15d0e5712758c5b6445d048cb50c56bf0404e9cf0708bce917e1f6ea58a5ac4c  result.json
db5e2488352ba0a6195f3483ccad7f72dfc36bf99f44abfe228850459668e8f1  validation.log
946094c05ee6395d70d4eb43aa7e9d873c87965165f779bb9491b86d6f279860  Erdos1052TwinMersenne.lean

終了時：研究報告のGitHub create_fileはReadTimeout、読戻しHTTP429。保存未確認、台帳未更新。
