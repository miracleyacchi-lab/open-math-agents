# Erdős 1052：圧縮方針の限界、二進森の Lean 統合、五進源と Graham 評価

2026年11月30日。親コミットは
[1240573](https://github.com/miracleyacchi-lab/open-math-agents/commit/1240573cecc64fea7897f0b0afe40b85d368b75e)。

**二進森の \(L_2\ge3\) を、元のユニタリ完全数の定義から Lean で証明した。**
五進森についても \(L_5\ge2\) と全葉数 \(L\ge5\) を形式化した。
一方、\(a\) の絶対有界性、および
\(W_2\le C(L_2+1)a^{1/4}\) は未証明である。

現在の対象は
[Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2)。
その結論は一様な \(a\) の上界の存在であり、今回の構造定理とは区別する。
元の定義と仮定は target_H2.txt に保存した。

## 1. 三つのタスクの結論

| タスク | 確定した内容 | 残る範囲 |
|---|---|---|
| 圧縮方針 | 既存の半指数評価は各頂点の2進付値に対するもの。整数の経路合成と源の整除性だけでは、任意の小さい冪の個別・直鎖評価を導けない | 完全な素数分解と全成分の非重複性を使う算術的改善の可否は未決定。「初等的には不可能」という定理はない |
| Lean 統合 | 完全な二進森の全指数分類、ExactBalance からの森の構成、四例外の排除、元の \(n\) の定義から \(L_2\ge3\) まで接続 | 元の \(\exists A\) は証明していない |
| 五進源・Graham | \(L_5=1\) の指数は1,2,4のみ。\(r_5,L_5\ge\tau(v)\)。一般の混合葉に対する根・分岐補正と無限範囲を含む積上界 | 全指数についての二葉排除、および一般の H2 を閉じる積の隔たりは未証明 |

紙上証明、有限の厳密検算、Lean による全称定理を混同しない。
どの結論を形式化したかは、各節と verification.json に明記した。

## 2. 定義と今回の形式化の出発点

通常素数は2,5以外の素数とする。有限集合 \(P\) は重複を持たず、

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p
\tag{E}
\]

を ExactBalance と呼ぶ。ExactData の仮定は、通常素数条件とこの等式だけである。

辺 \(p\to q\) は、通常素数 \(q\mid p+1\) を**すべて**採る。
\(D_2\) は \(2^a+1\) の全通常素因数からこの辺で到達する頂点の集合、
\(D_5\) は \(5^e+1\) から同じ操作で到達する集合である。
葉は通常の子を持たない頂点であり、

\[
p+1=2^{h_p}5^{t_p},\qquad h_p\ge1,\quad t_p\ge0
\]

と同値になる。葉数を \(L_2,L_5\) とする。

通常素数の付値を (E) の両辺で比較すると、全通常素因数の閉包、
通常部分の平方因子の不在、親の一意性、源因子の再供給禁止が従う。
子は親より小さいため森になる。これらを仮定に追加せず、
BalanceCore.lean と両森の構成ファイルで証明した。

## 3. タスク1：どの「限界」を証明できたか

### 3.1 個別の評価と累積評価の区別

既存の checked theorem は、二進源の子孫 \(p\) について

\[
2v_2(p+1)\le a\qquad(a\ge4)
\]

である。経路全体の \(\sum h_p\le a/2+O(1)\) を証明したものではなく、
混合負担 \(h_p+2t_p\) の同じ上界でもない。

また、各頂点・各無分岐鎖を一律に \(C_0a^{1/4}\) で抑える目標 I・II は、
全体の圧縮評価を得る十分な方法である。全体評価そのものが、必ず
同じ一律局所評価を要求するわけではない。重い鎖の個数を制御する方法も
論理上は残る。

### 3.2 弱い算術モデルに対する全指数の反例族

\(4\mid k,\ k\ge4\) とし、

\[
a=3k,\quad x=2^k,\quad
g=x^2-x+1,\qquad
q_j=\frac{x^2-x}{2^j}+1\quad(0\le j\le k-1)
\]

と置く。すると、すべての \(k\) について

\[
2^a+1=(x+1)g,\quad q_0=g,\quad
q_j+1=2q_{j+1},\quad q_{k-1}+1=2^{k+1}
\]

が成り立つ。各 \(q_j\) は奇数で \(1\bmod5\) である。個別の最大負担、
葉を除いた無分岐部分の負担、葉を含む全経路の負担はそれぞれ

\[
\boxed{k+1=\frac a3+1,\qquad k-1=\frac a3-1,\qquad
2k=\frac{2a}{3}.}
\]

である。したがって、これらの恒等式・整除性・偶奇・サイズ・線形予算だけからは、
任意の \(\theta<1\) に対する \(O(a^\theta)\) の個別・直鎖評価は出ない。
経路合成の補助整数 \(J_\gamma\) も、この族では常に1となる。

**これは完全な素数森の反例ではない。** 例えば \(k=4\) では
\(241\to121\to61\to31\) となり、121は合成数である。
源の相方17も \(17+1=2\cdot3^2\) で重複を起こす。
この反例族が証明するのは、明示した弱い仮定からの「導出不可能」である。
完全な素数条件を保った圧縮評価や H2 を反証していない。

### 3.3 今後の方針に対する判定

\(a/2\) の係数が完全な源の条件下でも最適だとは証明していない。
また「純算術的な機構はすべて不可能」とも結論できない。
未解決のカニンガム鎖や指数方程式に似ていることは、両者の厳密な還元ではない。

従って、目標 I・II を利用可能な補題として先に置く方針は採らない。
\(1/4\) 圧縮は条件付きの十分条件としてのみ保持する。
全源の相方と枝の全素因数が同時に存在できない、という新しい算術的制約を
証明できたときに初めて用いる。

詳しい定量的証明は [compression_limits.md](compression_limits.md)、
厳密な整数検算は compression_limits_check.py と独立の integer_path_check.py にある。

## 4. タスク2：全森の分類と H2 の葉数を Lean で統合

### 4.1 完全な二進源の全指数分類

BinarySource は、実際の有限森と、全根・全子を含む等式

\[
2^a+1=5^c\prod_{\text{根 }q}q,\qquad
p+1=2^{h_p}5^{t_p}\prod_{q\in\operatorname{Ch}(p)}q
\]

を持つ。根と葉は子集合から定義される。
分類結論や圧縮仮定をフィールドに入れていない。

TwoLeafClassification.lean の全称定理は

```lean
theorem BinarySource.two_leaf_classification
    {a : ℕ} (F : BinarySource a)
    (ha : 0 < a) (hleaves : F.leaves.card ≤ 2) :
    a = 1 ∨ a = 2 ∨ a = 6 ∨ a = 10
```

である。奇数、4の倍数、\(4m+2\) の全場合を覆う。
最後の場合は、源の5進付値の上界、二つの Aurifeuillean 因子、
森の無分岐性、FourStepFork・MinusFork を接続している。

四つの指数には明示的な実現を与えた。

| \(a\) | 通常頂点 | 辺 | 葉 |
|---:|---|---|---|
| 1 | \(3\) | なし | \(3\) |
| 2 | 空集合 | なし | 空集合 |
| 6 | \(13,7\) | \(13\to7\) | \(7\) |
| 10 | \(41,3,7\) | \(41\to3,\ 41\to7\) | \(3,7\) |

BinarySourceWitnesses.lean は、量化を明示した

\[
\bigl(\exists F:\mathrm{BinarySource}(a),\
|\operatorname{leaves}(F)|\le2\bigr)
\iff a\in\{1,2,6,10\}
\]

を証明する。左辺を単なる仮想的な根集合に置き換えていない。

### 4.2 ExactBalance からの実際の二進森

ExactBinaryForest.lean は、全通常根からの到達可能性 SourceReach を定義し、
実際に \(D_2\) と BinarySource を構成する。到達した通常素数が
\(P\) に入ることも証明しているため、集合との共通部分によって
不都合な子を落とすことはない。

SmallExponentExclusion.lean は

\[
\sum_{p\in P}v_2(p+1)=a
\]

を証明し、\(e\) の三つの場合から \(a=1,2,6,10\) を排除する。
予算がちょうど一致する \(a=2,6\) でも支持集合の完全一致を導き、
(E) に戻して \(e=1\) しかないことを使う。

統合結果は、元の H2 より弱い仮定で

```lean
theorem ExactData.three_le_binary_leaves
    (E : ExactData a e P)
    (ha : 0 < a) (he : 2 ≤ e) (h8 : ¬ 8 ∣ e) :
    3 ≤ E.L2
```

となる。[H2BinaryLeaves.lean](H2BinaryLeaves.lean) が入口である。

### 4.3 元の \(n\) に関する仮定への接続

UpstreamDefinitions.lean は、固定した formal-conjectures のコミットから、
properUnitaryDivisors と IsUnitaryPerfect の**二つの定義だけ**を原文どおり取り込んだ。
上流にある未完成の偶数性定理や未解決予想は import していない。

UnitaryNormalization.lean は、ユニタリ約数の和と素因数積の等式を証明し、
元の仮定

\[
\mathrm{IsUnitaryPerfect}(n),\qquad
\forall p,\ (p\text{ prime}\land p\ne2\land p^2\mid n)\iff p=5
\]

から偶数性を証明する。そして

\[
a=v_2(n),\quad e=v_5(n),\quad
P=\operatorname{primeFactors}(n)\setminus\{2,5\}
\]

に対する ExactData と \(a>0\) を得る。
factorization 2 と padicValNat 2 の一致、および葉集合の一致も形式化した。

最終的な元の \(n\) の定義に対する入口は

```lean
theorem upstream_H2_three_le_binary_leaves
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : 41 ≤ n.factorization 5)
    (h8 : ¬ 8 ∣ n.factorization 5) :
    3 ≤ (actualBinaryLeaves n).card
```

である。他の元の H2 の合同条件を削除・変更したのではなく、
この構造結論には不要なため、さらに弱い仮定で証明している。

## 5. タスク3：五進源のトップダウン展開

\(e=2^s v\)、\(s\in\{0,1,2\}\)、\(v\) 奇数と書く。
三つの源には次の完全な基礎成分が含まれる。

| \(s\) | 基礎源 | 必須の成分 | 葉 | 2進負担 |
|---:|---|---|---|---:|
| 0 | \(5+1=2\cdot3\) | \(3\) | \(3\) | 2 |
| 1 | \(5^2+1=2\cdot13\) | \(13\to7\) | \(7\) | 4 |
| 2 | \(5^4+1=2\cdot313\) | \(313\to157\to79\) | \(79\) | 6 |

\(v>1\) なら \((5^e+1)/(5^{2^s}+1)\) は1より大きい奇数で5と互いに素である。
従って追加の通常根が必要となる。既存の根や子孫との重複は、
同じ葉を共有することではなく、正確な収支への矛盾である。
これにより、一葉の完全な五進源は正確に \(e=1,2,4\) となる。

さらに

\[
5^e+1=\prod_{d\mid v}\Phi_{2d}(5^{2^s})
\]

の各因子が別の通常根を必要とするため、

\[
\boxed{r_5\ge\tau(v),\qquad L_5\ge\tau(v).}
\]

一般の円分多項式の値が互いに素だとは仮定していない。
共通の通常素因数があれば源の平方因子になり、ExactBalance が排除する。
この五進側の評価には原始素因数定理を必要としない。

| \(v\) の条件 | 強制される下界 |
|---|---|
| \(v=1\) | 正確に \(L_5=1\) |
| \(v\) が素数 | \(L_5\ge2\) |
| \(v\) が合成数 | \(L_5\ge3\) |
| \(v=p^k\) | \(L_5\ge k+1\) |
| 異なる素因数が \(k\) 個 | \(L_5\ge2^k\) |

下界が各指数で実現するとまでは主張していない。
元の \(e\ge41\) では \(v>1\) だから

\[
\boxed{L_2+L_5\ge3+\tau(v)\ge5.}
\]

ExactFiveForest.lean は実際の五進森を構成し、
\(e\ge5,\ 8\nmid e\) による \(L_5\ge2\) と全葉数 \(L\ge5\) を
Lean で証明している。支持集合の完全な分割
\(P=D_2\sqcup D_5\) と \(L=L_2+L_5\) も形式化した。
UnitaryNormalization.lean の元の \(n\) に対する系は
upstream_H2_two_le_five_leaves と upstream_H2_five_le_total_leaves である。
一般の \(\tau(v)\) 評価は紙上証明である。

### 二葉の場合に残ったもの

\(L_5=2,\ v>1\) なら \(v=p\) は奇素数であり、

\[
Q=\Phi_{2p}(5^{2^s})
=\frac{5^{2^s p}+1}{5^{2^s}+1}
\]

自身が素数でなければならない。基礎成分以外は、\(Q\) から降りる
完全な一本の鎖となる。さらに
\(Q\equiv1\pmod4,\ Q\equiv1\pmod5\) なので、
最初の子 \((Q+1)/2\) も通常素数でなければならない。

この全無限族を排除する証明はまだない。Aurifeuillean 恒等式も符号を確認した。
例えば

\[
\Phi_5(x)=(x^2+3x+1)^2-5x(x+1)^2
\]

は \(x=5\cdot\text{平方数}\) のときマイナス源を分解する。
対象のプラス源では

\[
\Phi_{10}(x)=(x^2-3x+1)^2+5x(x-1)^2
\]

となる。実際 \(\Phi_{10}(5)=521=11^2+20^2\) は素数である。
この恒等式を非自明な整数積の分解と読み替えることはできない。
詳細は [five_source.md](five_source.md)。

## 6. 一般の混合葉への Graham 評価

根集合を \(G\)、葉集合を \(\mathcal L\) とし、

\[
F(P)=\prod_{p\in P}\frac{p+1}{p},\quad
M_p=2^{h_p}5^{t_p},\quad
\rho_p=\frac{M_p\prod_{q\in\operatorname{Ch}(p)}(q-1)}{p-1}
\]

と置く。内部頂点では \(0<\rho_p\le1\) で、全森で厳密に

\[
\boxed{
F(P)=
\prod_{g\in G}\left(1-\frac1g\right)
\prod_{\ell\in\mathcal L}\frac{\ell+1}{\ell-1}
\prod_{p\notin\mathcal L}\rho_p
}
\]

となる。また

\[
r\le L,\qquad
L-r=\sum_{\deg^+(p)\ge2}(\deg^+(p)-1).
\]

これらは実際の等式だが、根・分岐ごとの補正は素数の大きさに依存する。
根や枝が一つ増えるたびに正の絶対量を失う、とは言えない。

### 有限範囲の外側も含む積評価

\(P_B=\{p\in P:p\le B\}\) とし、部分森の根のうち実際の源根ではない数を
\(J_B\) とする。葉から根への鎖の積を幾何的に評価すると、

\[
\boxed{
F(P)\le F(P_B)
\left(\frac{B+2}{B}\right)^{J_B}\frac1{1-S_B},
\qquad
S_B=\sum_{\substack{h\ge1,t\ge0\\2^h5^t>B+1}}
\frac2{2^h5^t}.
}
\]

\(S_B<1\) のときの評価であり、この無限和は有限個の有理数と幾何級数により
正確に計算できる。大きな素数や大きな葉を切り捨てていない。

「13が源根で \(2\bmod3\) の通常素数が存在しない」という構造については、
\(B=10000\) の厳密証明書から

\[
F(P)<1.98959288042<1.99
\]

を得る。この種類の排除は既存の global-followup に含まれており、
新しい H2 排除としては数えない。源根13の条件を外した同じ上界は
\(2.01135027523\) 未満だが2を超え、一般の場合の矛盾にはならない。

葉3を持たない森の簡潔な解析的上界
\(F(P)<12288/6815\) も再導出した。
PR44には、より強い \(F(P)<4194304000/2469682845<1.7\) がすでにある。
そのため \(3\in P\) の帰結も、新しい発見とは扱っていない。

### 葉容量の定数改善

葉の重みを \(h+2t\) とすると、重み \(w\) 以下の整数対
\((h,t)\), \(h\ge1,t\ge0\) の個数は
\(\lfloor(w+1)^2/4\rfloor\) である。
葉の重み総和の上界を \(W\) とすれば、

\[
W\ge\frac43L^{3/2}-L,\qquad L\le W/2,
\]

従って

\[
\boxed{L^3\le\frac{81}{64}W^2,\qquad
L_2^3\le\frac{81}{64}a^2.}
\]

以前の定数8を改善するが、指数 \(2/3\) は変わらない。
一般の H2 を閉じるには \(F(P)=R(a,e)\) と矛盾するほどの上界が必要であり、
単に \(F(P)<2\) であることだけでは足りない。
詳細は [global_graham.md](global_graham.md)。

## 7. 検証方法と成果物

Lean 4.33.1、Mathlib コミット
0df444a360eaa60ab8c11dca51a86af692955474 を使用した。
最終検証では22本の Lean ファイルを新規にビルドし、すべて終了コード0だった。
主定理の依存公理は propext、Classical.choice、Quot.sound のみである。
sorry、追加公理、未解決の上流定理は使っていない。

再現には、当該 Mathlib をビルドした環境で次を実行する。

```bash
ERDOS1052_LEAN_BIN=/path/to/lean-4.33.1/bin \
  python verify.py --mathlib /path/to/mathlib
```

verify.py はローカルの既存 olean を使わず、専用の空ディレクトリへ
依存順にすべてを再ビルドし、主定理の公理出力と四つの厳密検算器を確認する。
結果とソースハッシュは verification.json に記録する。
これは独立した Lean 検証であり、OMA の公式提出・採点を済ませたという意味ではない。

主な入口：

- [H2BinaryLeaves.lean](H2BinaryLeaves.lean)：ExactBalance から \(L_2\ge3\)。
- [UnitaryNormalization.lean](UnitaryNormalization.lean)：元の \(n\) の定義からの正規化と葉数。
- [ExactFiveForest.lean](ExactFiveForest.lean)：実際の五進森と全葉数。
- [semantic_audit.md](semantic_audit.md)：仮定、到達可能性、全源性の独立監査。
- [math_audit.md](math_audit.md)：三つの算術文書の独立監査。
- [verification.json](verification.json)：新規ビルドと公理・検算の記録。

## 8. 出典と未完了部分

数学的な一次資料：

- [Graham, Unitary Perfect Numbers with Squarefree Odd Part](https://www.fq.math.ca/Scanned/27-5/graham.pdf)。
- [Brent, Computing Aurifeuillian Factors](https://maths-people.anu.edu.au/brent/pd/rpb127.pdf)、式(6)。
- [固定した formal-conjectures の1052定義](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1052.lean)。

研究PRの利用箇所と著作権は NOTICE に記録した。
既存の PR44・PR49 の根補正・鎖分解、PR48 の障害、PR138568 のユニタリ約数積の補題を
明示して再利用している。

今回、任意葉数に対する圧縮評価、五進源の全二葉排除、元の H2 の絶対有界性は
証明していない。確定した資産は、元の定義からの二進・五進・全体の葉数下界、
一般の五進円分因子による下界、そして局所圧縮の弱いモデルに対する厳密な限界である。
