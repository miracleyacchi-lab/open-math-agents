# Lean 移植用の有限補題仕様

2026-12-01。これは今回の紙上証明の型・依存関係の準備資料であり、
Lean ソースをコンパイルしたという記録ではない。既存 K20/K21 は継承する。

## 1. 端点上界を優先して有限の算術核を切り出す

実数極限を先に形式化する必要はない。
task3/EXPLICIT_ENDPOINT_CHAIN_BOUND.md の有限定理は次の順序で分離できる。

| 補題 | 入力 | 結論・注意 |
|---|---|---|
| prefix_remainder_bounds | prime path p、m≥2、A_(i+1)=mA_i、Dp_n−CA_n=E>0 | 全 i≤n で整数 r_i=Dp_i−CA_i が1..D+E。整数 ℤ で逆向き正値性を先に示してから自然数へ移す。 |
| multiplier_bound | 正の r_i≤H と r_(i+1)=mr_i−D | m≤H+D。自然数版は mr_i=r_(i+1)+D と書ける。 |
| smooth_predecessor_unique | T は有限素数集合、mz=w+d、m は T-smooth、z は T-free | m は w+d の T-smooth 部分、z は残余部分。一意性は素因数分解で有限に証明する。 |
| indegree_one_path_block | 高々H状態、各状態の入次数≤1 | 有限経路は非反復か、最初の周期とその後の非反復尾部。周期への外部入辺がないことを明示する。 |
| periodic_affine_prime_obstruction | prime p、周期倍率積M、gcd(p,M)=1 | 法pのアフィン置換の0軌道は高々p回で復帰。より大きい素数のp整除は不可能。 |
| good_block_length | T-smooth倍率、T-free状態1..H、offset d≥1、始点prime p∉T | 辺数<H(p+1)。H=dという同一視をしない。 |
| inactive_edge_budget | T_i={s≤R prime : v_s(A_i)>v_s(D)} | inactive素因数を持つ辺数≤Σ_(s≤R prime)(v_s(D)+1)≤R+D。開始時点T_iで分類する。 |
| active_remainder_strip | p_i>R、s∈T_i | v_s(r_i)=v_s(D)。C,Dの互素性を加えない。 |
| small_prime_crossing | m≤R、strictly increasing prime labels | 最初にRを超える位置≤R、そこでのprime≤max(b,R²)。 |
| explicit_endpoint_cap | 上記全部 | B_0=max(b,R²)、B_(j+1)=B_j R^(H(B_j+1)+1)、W0=R+D。全p_i≤B_(W0+1)、n≤R+Σ_(j≤W0)(H(B_j+1)+1)。 |

H=D+E、R=2D+E。空鎖・空good block・連続bad辺を許す。
最後のblockにも架空の1辺分を上界へ足すため、添字はW0+1回になる。
追加公理、実数極限、ESS、Königの補題はこの有限定理には不要である。

## 2. 素数鎖の無理性への接続

主稿の直接証明は有理仮定から整数余り1..Dを作る。
上表の有限核が形式化できれば、任意の長さのprefixをこの有限上界へ
適用して矛盾する形にもできる。実数側で必要なのは
A_i≥2^i、正規化 telescoping、正の幾何尾部≤1 の補題である。
E_off の森コンパクト性には、さらに対角選択と積の一様尾部の接続が必要。
この部分を有限核の受理だけで形式化済みとはしない。

## 3. 有理数ポテンシャルと予算

root/EXACT_FOREST_POTENTIAL.md の床条件付き分岐補題は、
正の分母を払えば多項式不等式に帰着する。
指定子の損失は
(r+1)(qr−1)−(2q−1)^2(r+1−q)
=q(r+2−2q)^2+(q−2)(r+1)
の恒等式を利用する。

有限証明書の読み込みには、全4784値について unary inequalities と
floor/cap を検査する反射器を用意する必要がある。Pythonのexit0を
Leanの受理と同一視しない。無限smooth尾部の処理は幾何級数そのものの
形式化か、任意の有限指数集合に対する同じ有理上界で実装できる。

packingはWの閉じた式よりも、任意mに対する整数式
3(S−I−2K+1)≥3(2m+3)L−m(m+1)(2m+7)
を先に形式化すると、平方根・床関数を導入せずに済む。
葉の(u,v)単射、odd cost、49の除外、孤立した3の費用2を実際の森から
導出する接続が必須である。
