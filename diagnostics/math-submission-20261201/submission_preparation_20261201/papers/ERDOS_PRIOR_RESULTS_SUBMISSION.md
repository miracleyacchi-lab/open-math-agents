# Erdős 1052：源予算・指数上界・有限証明書の先行成果提出稿

更新日：2026-12-01。対象は元の
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`
である。本稿は、以前の研究枝に残っていた成果を、正確な仮定、コード、検証記録とともに提出可能な単位へ整理する。原 H2 の無条件証明は主張しない。今回の二子還元、新しい prime-ray 補題、phase9 の成果とは依存関係を共有するため、ファイル数や宣言数を単純に加算しない。

最も強い回収結果は、完全な素数収支式だけから得られる **\(e\le a2^a\)（\(a\ge3\)）** である。これは旧稿の \(e\le(a+4)a!\) より、適用範囲 \(a\ge3\) で強い。完全な Lean ソースと歴史的成功ログを回収し、9 モジュール・29 公理出力のハッシュと内容を照合した。今回新たに同じ9モジュールをコンパイルしたという意味ではない。[SB][SB-AUDIT]

## 1. 共通の定義と提出範囲

\(a,e\) は正の整数、\(P\) は \(2,5\) 以外の相異なる素数の有限集合とし、

\[
 (2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

を仮定する。通常素数とは \(2,5\) 以外の素数をいう。右辺で通常素数の指数は高々1なので、左辺の源因子と後続因子を通じて供給は一意であり、通常素数の平方や二重供給は禁止される。\(q\mid p+1\) という通常素数間の辺は \(q<p\) を満たす。全ての通常素因数を含めた完全な閉包は、二つの源に対応する互いに交わらない森 \(P_2,P_5\) に分かれる。[SB][ODD]

\[
 F(T)=\prod_{p\in T}(1+1/p),\qquad
 H_i=\sum_{p\in P_i}v_2(p+1),\quad
 T_i=\sum_{p\in P_i}v_5(p+1).
\]

さらに

\[
 c=v_5(2^a+1),\qquad X=c+T_2,\qquad Y=H_5
\]

と置く。すると \(a=H_2+Y\)、\(e=X+T_5\) である。旧稿の記号 \(k,m\) は、それぞれ本稿の \(X,Y\) に対応する。ここでの \(X\) はシクロトミック源の5進予算であり、例外内部頂点数 \(K(P)\) とは異なる。

元の H2 はこれに加えて \(e\ge41\)、\(8\nmid e\) および既存の合同除外を含む。本稿では、それらが必要な結果だけに明示する。\((E)\) を仮定する定理を、合同条件だけの候補集合についての定理へ置き換えない。

## 2. 提出単位と検証段階

| 単位 | 正確な成果 | 現在の証拠 | 提出で維持する境界 |
|---|---|---|---|
| E01 | \((E),a\ge3\Rightarrow e\le a2^a\) | 完全 Lean と歴史的成功生ログ。今回ソース・ログ一致を再監査。 | \(a\) の絶対上界ではない。全 parent への新たな統合実行とは別。 |
| E02 | 有限有理積の全成分上界、\(e\le2X2^Y<2X5^X\)、源予算の離散区間 | 3つの一般モジュールと正確な入力条件。 | 森の構築・源の完全相殺を全てこの3モジュール内で形式化したとはしない。 |
| E03 | 源の任意の子孫に対する \(2v_5(p+1)<e\)、\(2v_2(p+1)\le a\) | `OddSuccPath` と端点の源整除を入力する完全 Lean。 | 頂点ごとの上界であり、一本の道の付値和の上界ではない。 |
| E04 | 偶数 \(e=2h>0\) の非末端源根積 \(B_h\) に \(11^h<2B_h\) | 完全 Lean と歴史的成功記録。 | \(B_h\) は非末端**源根**の積。全内部頂点や全葉の積ではない。 |
| E05 | \(a\ge24\) で全二進森の重み \(a/2<W_2\le a\) | 回収済み予算式から本稿§4で短く導出。上界に使う予算算術は形式化済み。 | 下界そのものの旧 Lean ログは確認していない。葉だけの重みでも、intercept の binary digit 数でもない。 |
| E06 | \(a\) 奇数なら各非自明な円分源が正の5進予算を持ち、\(d(a)\le X+1,\ \Omega(a)\le X\) | 最終 finite-precision 紙稿、厳密整数監査コード・記録を回収。 | 紙上の一般定理。Lean 未形式化。素因数の**値**の有界性は結論しない。 |
| E07 | \(e=67t\)、\(t\) 奇数の排除 | 完全 Lucas–Pratt 証明書を今回再実行、31再帰素数、exit0。 | 整数証明書の再検証。Lean の最終受理とは別。 |
| E08 | 偶数 \(2\le a\le240\)、\(e\ge5,8\nmid e\) の有限排除；3・7強制と源衝突補題 | 原稿と正確な finite certificate / 旧補助Leanを回収。 | 個別の一般補題・有限検証・owner報告を分離。全域での \(a\) 上界を主張しない。 |

E01–E04 のソースは commit `eec8956ac76d41942e585b491fe1f4497a63ec0c` にある。E06 の最終稿は `f1ad4c7976baa35c648aa2d7c91de525481b559d`、E07 の修正枝は `068ac3507d602927f880837edb18393651c52ea9`。全16回収 head の対応は [回収台帳][RECOVERY] に保存した。研究枝中の `pr_sources/` は他の著者の上流資料の写しを含むため、独立した未提出成果として数えない。

## 3. 有理数ギャップからの指数上界

### 3.1 有限有理積の一般補題

正の整数からなる有限集合 \(S\)、\(m=|S|\)、整数 \(0<D<N\) に対し

\[
 D\prod_{x\in S}(x+1)=N\prod_{x\in S}x
\]

ならば、全ての \(x\in S\) について

\[
 x\le\bigl[m(D+1)+1\bigr]^{2^{m-1}}. \tag{1}
\]

Lean の `Erdos1052RationalProduct.component_bound` はこのままの自然数定理である。素数性や極限操作を必要としない。証明は残りの有理積が1より大きいこと、その整数分子と分母の差が少なくとも1であること、最小の残り成分を除去すると分母が \(D'(x+1)\) に更新されることを用いる有限帰納法である。[PRODUCT]

### 3.2 完全収支から直接 \(e\le a2^a\)

\((E)\) の2進付値から \(|P|\le a\)。\(a\ge3,e>0\) のとき
\(S=P\cup\{2^a,5^e\}\) は \(|S|\le a+2\) を満たし、全要素は正で、

\[
 \prod_{x\in S}(1+1/x)=2.
\]

(1) に \(D=1,N=2\) を適用し、

\[
 5^e\le(2a+5)^{2^{a+1}}
 =\bigl((2a+5)^2\bigr)^{2^a}
 \le5^{a2^a}
\]

を得る。最後の段階は、全ての \(a\ge3\) に成立する \((2a+5)^2\le5^a\) による。従って

\[
 \boxed{e\le a2^a.} \tag{2}
\]

正確な最終宣言は `Erdos1052ExactExponent.five_exponent_le_binary`。入力は \(a\ge3\)、\(e>0\)、\(P\) の素数性と \(2,5\) 除外、および \((E)\) であり、仮説として葉数や例外数の上界を追加していない。[EXACT]

旧稿の \(e\le(a+4)a!\) は provenance として保存し、範囲 \(a\ge3\) の主結果は (2) へ更新する。これは固定 \(a\) の検査を有限化する上界である。\(a\) 自身を有界化しないため、原 H2 を閉じない。[FACTORIAL-E]

### 3.3 源の交換量 \(X,Y\) による、より局所的な上界

完全な二森の相殺は

\[
 (1+2^{-a})F(P_2)=\frac{5^X}{2^Y},\qquad
 (1+5^{-e})F(P_5)=\frac{2^{Y+1}}{5^X}
\]

を与え、従って

\[
 2^Y<5^X<2^{Y+1},\quad X>0,\quad 2X\le Y<3X. \tag{3}
\]

`Erdos1052SourceBudget.source_budget_exchange` の Lean 入力は、完全森そのものではなく
\(a=H_2+Y\)、\(e=X+T_5\)、
\(2^a+1\le2^{H_2}5^X\)、\(5^e+1\le2^{Y+1}5^{T_5}\)
という明示的な整数式である。[EXCHANGE]

五進森では \(S=P_5\cup\{5^e\}\) に \(|S|\le Y+1\)、
\(5^X\prod(x+1)=2^{Y+1}\prod x\) が成立する。(1) と (3) から

\[
 5^e\le\bigl[(Y+1)(5^X+1)+1\bigr]^{2^Y}
 \le\bigl(5^{2X}\bigr)^{2^Y},
\]

すなわち

\[
 \boxed{e\le2X2^Y<2X5^X.} \tag{4}
\]

`Erdos1052FiveSourceExponent.five_source_exponent_bound` は、正値性、集合の濃度、\(5^e\in S\)、積の等式、\(X>0,Y<3X,5^X<2^{Y+1}\) を入力する。この型を、実際の完全森への接続済み定理と混同しない。[FIVE-EXP]

実際の森では \(X\le e\) なので、「\(e\) の一様有界性」と「\(X\) の一様有界性」は同値になる。特に \(e\to\infty\) の実解列では \(X,Y\to\infty\) が必要である。交換比 \(5^X/2^Y\) の極限が有理数だとは結論しない。

## 4. 全二進森の重み \(W_2\)：M04 の正確な再接続

ここでは

\[
 W_2:=\sum_{p\in P_2}\bigl(v_2(p+1)+2v_5(p+1)\bigr)
 =H_2+2T_2
\]

と定義する。**全頂点の和**である。phase9 の「canonical intercept に含まれる二進1桁数の最大値」も旧稿では \(W_2\) と書かれているが、別の量であるため同一視しない。

上界は (3) より直ちに

\[
 W_2=H_2+2T_2\le H_2+2X\le H_2+Y=a.
\]

下界には \(c=v_5(2^a+1)\le2\) を使う。この既存の源上界は、\(c\ge3\) なら \(a=50u\)、\(u\) 奇数となり、\(41,101\mid2^a+1\) がともに3を供給して衝突することから得られる。[SOURCE-CAP]

源の整数不等式と \(5<8\) から

\[
 2^{2a}<(2^a+1)^2
 \le2^{2H_2}5^{2T_2+4}
 <2^{2H_2+6T_2+12}
 \le2^{3W_2+12}.
\]

従って \(2a<3W_2+12\)。\(a\ge24\) なら \(2a-12\ge3a/2\) なので

\[
 \boxed{a/2<W_2\le a\qquad(a\ge24).} \tag{5}
\]

これは回収された源予算式からの紙上の導出である。下界 (5) そのものの旧 Lean 成功ログを発見したとは主張しない。また \(W_2\) の大きさは、葉数や例外数が増える仕方を制御しない。

## 5. 任意の子孫の付値と偶数五進源の非末端質量

### 5.1 一本の道の厳密な入力

`OddSuccPath p r` は、\(p\ge3\) が奇数である零長の道と、偶数 \(m\ge2\) を用いた辺
\(r'+1=mr\) の有限反復で定義する。途中の素数性は算術抽象に不要である。素数の実際の後続関係からこの道を作る補題もある。[DESCENDANT]

この道と \(r\mid5^e+1\)、\(v_5(p+1)\ge1\) から

\[
 \boxed{2v_5(p+1)<e};
\]

同じ道と \(r\mid2^a+1\)、\(a\ge4\) から

\[
 \boxed{2v_2(p+1)\le a}
\]

を得る。最終宣言は `five_descendant_padicValNat_bound` と
`two_descendant_padicValNat_bound`。道の affine 表現
\(r+D=A(p+1)\)、\(A\le D<2A\) を用いる有限整数証明である。

これは個々の頂点の制約である。異なる段の5進付値を足して同じ右辺を得る推論はしていない。例外頂点が多数ある可能性をこの結果だけで排除できない。

### 5.2 偶数源の非末端根積

\(e=2h>0\)、\(M_h=(25^h+1)/2\) とする。\(M_h\) の通常素因数のうち、\(p+1\) に通常素因数を持つものを非末端源根と呼び、その積を \(B_h\) とする。

末端源根は \(p=2\cdot5^{2k}-1\)、\(k\ge1\) の形になり、

\[
 p\mid5^e+1\quad\Longrightarrow\quad8k^2+2k\le e.
\]

末端源根の積 \(T_h\) は \(T_h^4<5^{2h}\) を満たす。完全収支から \(M_h\) の平方因子が禁止され、\(2T_hB_h=5^{2h}+1\)。従って

\[
 (2B_h)^4>5^{6h}>11^{4h},\qquad
 \boxed{11^h<2B_h.} \tag{6}
\]

最終宣言 `Erdos1052Eleven.even_seed_growth_eleven_from_balance` の入力は \(h>0\)、有限集合 \(P\) の素数性、および
\((2^a+1)(25^h+1)\prod(p+1)=2^{a+1}5^{2h}\prod p\)
だけである。これは源根における質量の下界であり、非末端根の**個数**の発散を直ちに与えない。[ELEVEN][TERMINAL]

## 6. 奇数 \(a\) の全約数予算：未形式化の一般紙上定理

\(a\) が奇数なら3は二進源に一度だけ現れ、他の頂点は \(1\pmod3\)。また \(c=0\)、\(X=T_2\) である。\(d\mid a\) ごとに

\[
 N_d=\Phi_{2d}(2),\qquad
 2^a+1=\prod_{d\mid a}N_d
\]

とし、その根からの完全な子孫森を \(S_d\)、5進費用を \(K_d=\sum_{p\in S_d}v_5(p+1)\) と置く。実際の収支では源の通常素因数が一度しか現れないため、これらの森は互いに交わらない。一般の円分値が常に互いに素だという主張ではない。

最終稿は

\[
 K_1=0,\qquad K_d\ge1\ (d>1),\qquad \sum_{d\mid a}K_d=X
\]

を証明し、従って

\[
 \boxed{d(a)\le X+1,\qquad\Omega(a)\le X,\qquad
 2^{\omega(a)}\le X+1.} \tag{7}
\]

を得る。\(d(a)\) は約数個数（他稿の \(\tau(a)\)）、\(\Omega(a)\) は重複込みの素因数個数、\(\omega(a)\) は異なる素因数個数である。[ODD]

証明は二段階に分かれる。平方因子のない \(d>1\) では Möbius 反転から \(N_d\equiv3\pmod8\) であり、\(3\pmod8\) の源根に正の5進費用が生じる。平方因子を持つ \(d\) では \(b=\operatorname{rad}(d)\)、\(h=d/b\ge3\)、\(x=2^{-h}\) として、正規化円分積

\[
 P_b(x)=\prod_{c\mid b}(1+x^c)^{\mu(c)}
\]

の上下界を、費用0の純二進森の葉からの積上界と比較する。最終稿§3.4は \(\omega(d)\) の両偶奇を扱う。従来の「異なる素因数が二つ以上」という条件は不要になっている。

この定理は \(a=p^\alpha\) の \(\alpha\le X\le e\) を与えるが、素数 \(p\) の値を制御しない。固定 \(e\) から \(a\) 有界を結論することはできない。一般定理は紙上の証明であり、付属の有限整数監査が全称命題の代わりになるとはしない。[ODD-CODE]

## 7. e67：完全整数証明書と Lean 候補の分離

\[
 Q=11293772630057337854244300009061892827351888021
   =\frac{5^{67}+1}{6}.
\]

回収した標準ライブラリのみの証明書は、31個の再帰的な素数に対し、\(N-1\) の**完全な**素因数分解と Lucas の乗法位数条件を検証する。今回、原ソースを変更せず再実行し、exit0 と全31素数・全合同条件の成功を確認した。source SHA256 は
`889fcc339942c8b81c323e04aa54a0f90c67d43c22ae2e0bf0e87f63d69d861f`。[E67-CODE][E67-CHECK]

整数証明書はさらに

\[
 7717\mid Q+1,\qquad17\mid7717+1
\]

を確認する。\(e=67t\)、\(t\) 奇数なら \(5^{67}+1\mid5^e+1\) なので、\((E)\) の閉包から
\(Q\in P\Rightarrow7717\in P\Rightarrow17\in P\)。しかし \(17+1=18\) が通常素数3の平方を供給するため矛盾する。従って

\[
 \boxed{e\text{ 奇数}\Rightarrow67\nmid e.} \tag{8}
\]

原 Lean 候補 `Erdos1052SixtySevenExclusion.lean` と pin 対応の generator も回収した。旧資料には import 不在、局所証明の修正、private 宣言名の監査に関する異なる時点の記述が残る。今回の新しい記録は**整数証明書の成功だけ**であり、e67 の最終 Lean 公理監査が新たに通ったとは記録しない。別の e94 補題やその既存検証と結合して件数を増やさない。[E67-NOTE]

## 8. その他の先行成果：吸収・有限性・未接続を明示する

| 資料群 | 残す価値のある正確な結論 | 現在の扱い |
|---|---|---|
| 偶数 \(a\le240\) | \((E),e\ge5,8\nmid e,a\) 偶数なら \(a\ge242\)。小区間117組と追加243組。a=22は有理積上界、a=128は14段Lucas証明書を使用。 | [最終原稿とコード][FINITE240]を回収。360組はケース数であって360独立定理ではない。今回全ケースを再実行していない。全域上界とは逆向きの必要下界。 |
| 3の強制 | \((E),a\ge1,e\ge2\Rightarrow3\in P\)。小素数完全列挙と、全ての大きい葉・祖先を覆う幾何級数の上界。 | [紙上の一般証明][THREE]と厳密数値コード。一般部分の新 Lean 受理は主張しない。 |
| 7の強制 | \((E),a\ge7,e\ge6\Rightarrow7\in P\)。元H2の小aを別処理すれば全H2候補で7が強制される。 | [全偶奇版][SEVEN]が旧「3が源にある場合」版を含む。二つを独立新結果として加算しない。 |
| 偶数 e の源衝突 | \(e\) 偶数、\(8\nmid e\)、通常素数 \(q\mid2^a+1\) なら \(1027\nmid q+1\)。種 \(q=2053\) は \(a=1026\cdot\mathrm{odd}\) を排除。 | [最終記録][SIEVE1027]には16宣言のowner成功報告がある。今回の9-module raw-log再監査とは別。63種や30候補を独立定理数にしない。 |
| 固定成分数の上界 | \(k=|P|\ge1\) を固定すれば \(a\le5\cdot2^k k!\)。 | [旧原稿][FACTORIAL-A]を保存。後続の両森コンパクト性・還元と重複する有限化の背景であり、\(k\) の絶対上界は未証明。 |
| 純局所モデルへの反例 | 局所閉包と両付値予算の一致だけでは完全な源の包含を代替できない。大きい smooth 葉で5進費用を安く供給できる。 | [完全な整数例と監査][GLOBAL]を、誤った追加結論を防ぐ付録として保存。Erdős1052そのものの反例ではない。 |

元 H2 への正式 PR としては、既に準備した二子還元に必要な結果を選んで接続する。上の補助定理一つ一つについて、現行カタログに適格な未解決IDがあるとは確認していない。研究ノート・独立補助定理の原稿は提出できるが、無関係な ID の `proofs/` ファイルとして追加しない。既マージの先祖結果は著者帰属を残し、成果の再提出対象から外す。

## 9. 歴史的9モジュールの再監査記録

2026-11-30 04:36:14 UTC の記録は Lean 4.33.1、Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`、FormalConjectures pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` による。今回、各 `.lean` と `.check.log` を `manifest.json` / `verification.json` の SHA256 と照合し、全て一致した。生ログ中の公理名と `printed_axioms` も全29件一致し、許可された `propext`, `Classical.choice`, `Quot.sound` 以外は記録されていない。[SB-AUDIT]

| モジュール | `#print axioms` 記録数 | 役割 |
|---|---:|---|
| `EvenSeedGrowth.lean` | 1 | 既存の偶数源基礎。旧コピーを再計数しない。 |
| `TerminalExponentBound.lean` | 2 | 末端根の \(8k^2+2k\le e\)。 |
| `RationalProductBound.lean` | 1 | 全成分上界 (1)。 |
| `SourceBudgetExchange.lean` | 7 | 交換区間、整数予算、明示入力からの系。 |
| `TerminalMassGrowth.lean` | 4 | 有限末端積の4乗上界と非末端質量。 |
| `EvenSeedEleven.lean` | 2 | 実際の源根を用いた (6)。 |
| `FiveSourceExponentBound.lean` | 3 | 明示源積からの (4)。 |
| `ExactBalanceExponentBound.lean` | 1 | 完全収支から直接 (2)。 |
| `DescendantValuationBound.lean` | 8 | 子孫の2進・5進付値上界。 |

29は公理監査の対象数であり、ソース中の全補助宣言数でも、29個の独立新定理という意味でもない。この9ファイルには以前からある2依存ファイルを含む。今回の fresh Lean パッケージや phase9 66ファイルと重複を除かず足し合わせない。

### 提出時の記述

本稿の主張に使える表現は「完全ソースと歴史的 kernel-success 記録を回収し、ソース・生ログ・公理出力の一致を再監査した」である。「全9ファイルを今回再コンパイルした」「原 H2 が解決した」「元上流で受理された」とは書かない。e67だけは、別記録により今回の整数証明書の再実行成功を明記できる。

## 出典と再現用入口

[SB]: ../source/erdos_prior_extra/erdos1052-source-budget-20261130/diagnostics/erdos1052-source-budget-20261130/README.md
[SB-AUDIT]: ../verification/source_budget_historical_audit.json
[RECOVERY]: ../source/erdos_prior_extra/RECOVERY_SUMMARY.json
[PRODUCT]: ../source/erdos_prior_extra/erdos1052-source-budget-20261130/diagnostics/erdos1052-source-budget-20261130/RationalProductBound.lean
[EXACT]: ../source/erdos_prior_extra/erdos1052-source-budget-20261130/diagnostics/erdos1052-source-budget-20261130/ExactBalanceExponentBound.lean
[EXCHANGE]: ../source/erdos_prior_extra/erdos1052-source-budget-20261130/diagnostics/erdos1052-source-budget-20261130/SourceBudgetExchange.lean
[FIVE-EXP]: ../source/erdos_prior_extra/erdos1052-source-budget-20261130/diagnostics/erdos1052-source-budget-20261130/FiveSourceExponentBound.lean
[DESCENDANT]: ../source/erdos_prior_extra/erdos1052-source-budget-20261130/diagnostics/erdos1052-source-budget-20261130/DescendantValuationBound.lean
[ELEVEN]: ../source/erdos_prior_extra/erdos1052-source-budget-20261130/diagnostics/erdos1052-source-budget-20261130/EvenSeedEleven.lean
[TERMINAL]: ../source/erdos_prior_extra/erdos1052-source-budget-20261130/diagnostics/erdos1052-source-budget-20261130/TerminalExponentBound.lean
[ODD]: ../source/erdos_prior_extra/erdos1052-finite-precision-and-odd-source-budget-20261129/diagnostics/ERDOS1052_FINITE_PRECISION_AND_ODD_SOURCE_BUDGET_20261129.md
[ODD-CODE]: ../source/erdos_prior_extra/erdos1052-finite-precision-and-odd-source-budget-20261129/diagnostics/erdos1052_odd_source_divisor_budget_audit.py
[SOURCE-CAP]: ../source/erdos_prior_extra/erdos1052-finite-precision-and-odd-source-budget-20261129/diagnostics/ERDOS1052_H2_FERMAT_ROOT_RIGIDITY_20261129.md
[FACTORIAL-E]: ../source/erdos_prior_extra/erdos1052-finite-precision-and-odd-source-budget-20261129/diagnostics/ERDOS1052_FACTORIAL_E_BOUND_20261129.md
[FACTORIAL-A]: ../source/erdos_prior_extra/erdos1052-finite-precision-and-odd-source-budget-20261129/diagnostics/ERDOS1052_FACTORIAL_COMPONENT_BOUND_20261129.md
[E67-CODE]: ../source/erdos_prior_extra/erdos1052-e67-pratt-correction/diagnostics/erdos1052_e67_pratt_certificate.py
[E67-CHECK]: ../verification/e67_integer_certificate/verification.json
[E67-NOTE]: ../source/erdos_prior_extra/erdos1052-e67-pratt-correction/diagnostics/ERDOS1052_H2_PRIME_CHAIN_67_94.md
[FINITE240]: ../source/erdos_prior_extra/erdos1052-finite-even-a-240-pratt-20261129/diagnostics/ERDOS1052_FINITE_EVEN_A_240_PRATT_20261129.md
[THREE]: ../source/erdos_prior_extra/erdos1052-finite-precision-and-odd-source-budget-20261129/diagnostics/ERDOS1052_THREE_FORCED_CUTOFF128_20261129.md
[SEVEN]: ../source/erdos_prior_extra/erdos1052-finite-precision-and-odd-source-budget-20261129/diagnostics/ERDOS1052_SEVEN_FORCED_ALL_H2_20261129.md
[SIEVE1027]: ../source/erdos_prior_extra/erdos1052-finite-precision-and-odd-source-budget-20261129/diagnostics/ERDOS1052_EVEN_E_1027_SOURCE_SIEVE_20261129.md
[GLOBAL]: ../source/erdos_prior_extra/erdos1052-finite-precision-and-odd-source-budget-20261129/diagnostics/ERDOS1052_GLOBAL_BUDGET_AND_LEAN_EXCLUSIONS_20261129.md
