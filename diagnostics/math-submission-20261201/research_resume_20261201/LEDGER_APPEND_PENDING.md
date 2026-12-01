# 共同研究台帳への追記案 — 未反映

2026-12-01（JST）。最新取得済み台帳blob:
00f00853d74db21eb4651516bdc56d28fea8abb0（§17まで）。
以下のM27–M31/C15は追記時に最新の採番と再照合する。
既存本文を置換・削除しない。

新しい研究ブランチ research/erdos1052-prime-ray-generalization-20261201
の作成はGitHub HTTP429（heavy server load）で成功確認できていない。
新しい公開コミット、PR、公式CI、Lean受理は主張しない。
本案と全証明は今回の成果物に保存する。

## 18. 手動研究：任意倍率の素数鎖、明示端点上界、全森potential

対象は従来の原H2。ユーザーの指示でPR手続きから証明研究へ戻った。
開始時は429で最新版を取得できず、以前の添付ノートを回収して継続。
途中で最新版§17までを取得し、93012bytesの原本とGit blob、
SHA256 209572ac2326c514184ec89067586e516ad79187e7cb9176b81843310ac2a699
を照合した。M22–26、K20–32、旧小素数強制、R2検証状態を保持。

**M27（紙上、独立監査済み）**：
任意の整数倍率m_i≥2と素数列p_i=m_i p_(i−1)−1について、
A_i=∏m、q=lim p_i/A_i は無理数。ray Euler productも無理数。
q=C/Dなら余りr_i=Dp_i−CA_i∈[1,D]、従ってm_i≤2D。
無限回出現する倍率素因数Tについて分母のT-part Gを除くと、
z_i=r_i/G は1..D/GのT-free状態となる。
w+D/GのT-smooth partから前状態を一意復元でき、有限graphの
入次数≤1から最終周期化。周期アフィン写像を鎖上素数で割った
有限置換の0への復帰により、後続素数が真の倍数になり矛盾。
旧mixed-ray稿のD≤2000、smooth numerator、gcd(D,10)、
mod3条件を全て除去し、固定smooth倍率支持も不要にした。
文献全体への新規性主張ではない。

**M28（紙上、独立監査済み）**：
E_off(P)=|P|−最長鎖頂点数とする。これは全葉L/内部例外Kとは別量。
固定BについてE_off≤Bの正指数ExactBalance tripleは有限。
tail≤(B+2)/Hで積を保つsupport diagonalを取り、
有限支持は付値・最大素数分母で排除。
第二のchain-membership diagonalによりcofinite rayが残り、
M27と有理目標が矛盾。a有界から|P|≤a、さらにe→∞時の
2進付値矛盾で両指数有界。従ってa_j→∞⇒E_off(P_j)→∞。
A_off(B)の明示式はまだない。有限葉の有理積極限には少なくとも
二つの無限連結成分が必要だが、複数成分の積は未排除。

**M29（紙上、極限なし明示上界、独立監査済み）**：
固定prime bとC,D,E>0、p_0=b、Dp_n−CA_n=E の任意倍率素数鎖。
C,Dの互素性不要。H=D+E,R=2D+E,W0=R+D、
B0=max(b,R²)、B_(j+1)=Bj R^[H(Bj+1)+1]。
全m≤R、全p≤B_(W0+1)、
n≤R+Σ_(j=0)^W0[H(Bj+1)+1]。
正のendpointから全余り1..H。active sをv_s(A)>v_s(D)で定義。
inactive sを含む辺は総数≤π(R)+Ω(D)≤R+D。
good blockは固定active支持のT-free有限状態に正規化され、
開始prime pに対し長さ<H(p+1)。
small-prime crossing≤max(b,R²)と有限回の高さ反復で閉じる。
極限・König・ESS不要。一般L有界からb,D,Eを抑える段階は未証明。

**M30（紙上＋厳密計算）**：
奇数eの全ordinary forest。孤立3以外p≡1mod3。
T(1,2,3,4)=(1,4/7,1/7,11/14)で全偶数effective multiplierに
(1+T(parent))/m≤T(child)。選択子分割による全森不等式。
さらにfloor θ(q)≥1/(q+1)を保つsmooth-unary下降DPなら
任意分岐にもη=M∏(q−θq)/(p−θp)<1が成立。
指定branch child qに対し
η≤(1−θq/q)(1+1/(2q−1)²)。
H100000、4784potential、159189unary制約、20有限候補葉、
全無限smooth-tailを含めたU=2.004018284837852968...<401/200。
a≥14,e≥41 oddなら7,19,31,79,127,199,499必須葉と8必須辺。
61の親は本certificateでは{487,1951,3049}、a≥42。
小必須頂点・a下界は既報との重複を新発見に数えない。
U>2、偶数e未処理、全H2の上界ではない。

**M31（紙上）**：
odd eの完全森でS=a+e−v5(2^a+1)、I=内部数。
W(n)=3が3個、5が5個、...の先頭n項和とすれば
S≥I+2K+W(L)−1。
全m≥0について
3(S−I−2K+1)≥3(2m+3)L−m(m+1)(2m+7)。
3の費用2、他の内部のodd cost、例外の費用≥3、
相異なる葉の指数対、49除外によるshiftを使用。
旧M03のL^(3/2)増大指数を新規扱いしない。
LやKの無条件上限ではない。

**C15（今回実行、整数/Fraction）**：
逆復元139741状態/74735辺、mod15の16最小遷移/2556有限経路、
packing10404値/200deficit恒等式、33葉候補有限積のforcing、
root全森certificate、独立trial-division/逆方向tail検算が成功。
全森JSONは再生成でbyte一致。endpoint有限検算は654prime prefixes、
3674正端点ケース（非互素C,D1330、good blocks1407、
非自明G除去441）で成功。
一般定理の根拠は各紙上証明であり、有限検算だけではない。

証明ファイル：
task3/SMOOTH_PRIME_RAY_IRRATIONALITY.md、
task3/EXPLICIT_ENDPOINT_CHAIN_BOUND.md、
task1/MULTIRAY_BARRIER_AND_ENDPOINT_FINITENESS.md、
root/EXACT_FOREST_POTENTIAL.md、
task2/SOURCE_BUDGET_PACKING.md。
全独立監査、実行コード、結果JSON、最新台帳snapshot、
verification.json、SHA256SUMSを成果物に収録。

新規Lean実行0。K20/K21の明示Aは継承、R2の全体kernel検証は保留。
原H2、一般L有界⇒K有界、L→∞排除、一般L5≥3は未解決。
次の具体的な壁は複数rayの
Z=D∏p−C∏A、Z'=mZ−D∏_(other)p に現れる交差先端積の制御。
単一rayの有限状態化やirrationalityを積へ無条件に適用しない。
