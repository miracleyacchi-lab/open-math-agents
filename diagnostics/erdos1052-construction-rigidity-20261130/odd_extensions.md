# 原等式からの奇数倍拡張の制約

調査・検証日：2026-11-30（日本時間）。

この文書は、既存 PR の分類定理を今回の repeated-5 の枝へ適用する証明を記録する。元の H2 の有界性も、その否定も証明していない。分類定理の数学的内容は既存研究であり、今回の新規発見として扱わない。

## 1. 定義

$a,e\ge1$、$P$ は 2,5 以外の相異なる素数の有限集合とする。

$$
E(a,e,P):\quad
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p.
$$

これは $n=2^a5^e\prod P$ がユニタリ完全数であるための積の等式である。Lean の `ExactBalance` は、この整数等式自体を表す。自然数 $a,e$ の正値性を定義内に含めていないので、整数 $n$ のユニタリ完全性との同値を述べるときは $a,e\ge1$ を保持する。

以下では同じ $e$ に対する二つの等式 $E(a,e,P),E(b,e,Q)$ を扱う。

## 2. 源の整除から支持包含を導く

`Rigidity.support_mono_of_seed_dvd` は

$$
2^a+1\mid2^b+1\quad\Longrightarrow\quad P\subseteq Q
$$

を二つの原等式から証明する。

要点は、$P\setminus Q$ が空でなければ、その最大素数 $p$ を取ることにある。下側の等式で $p$ は、源 $(2^a+1)(5^e+1)$ またはある $q+1$ から供給される。源は上側の源を割る。後者の場合、$p\mid q+1$ と奇数性から $q>p$ なので、最大性により $q\in Q$ である。いずれの場合も上側の等式の左辺に $p$ が現れ、右辺では $p\ne2,5$ だから $p\in Q$ となり矛盾する。

これは「古い素数を全部保持する」と仮定した議論ではない。包含関係が等式から強制される。

## 3. 共通部分の正確な消去

$T=Q\setminus P$ とし、$2^b+1=(2^a+1)R$ と書く。源の正値性と整除性から $a\le b$ である。

二つの等式から、正の共通因子

$$K=2^{a+1}5^e\prod_{p\in P}p$$

を消去すると

$$
(2^a+1)R=2^b+1,\qquad
R\prod_{p\in T}(p+1)=2^{b-a}\prod_{p\in T}p. \tag{N}
$$

これが既存 PR #78561 の neutral-extension の仮定そのものである。`NeutralBridge.lean` は、支持包含、自然数の差 $b-a$、正値性、積の分割、消去を全て証明している。

$b=am$、$m$ が奇数なら、$x+1\mid x^m+1$ を $x=2^a$ に適用して必要な源の整除を得る。

## 4. 既存分類を原等式へ適用した結論

[PR #78561](https://github.com/lefttosolve2/open-math-agents/pull/78561) の
`NeutralExtension.unconditional_unique_multiplier` は、$a\ge5,m>1$、$m$ 奇数と (N) から

$$
m\text{ は奇素数},\quad m\mid a,\quad
\forall r\;(r\text{ が奇素数かつ }r\mid a\Rightarrow r=m)
$$

を与える。同 PR の `no_three_multiplier` と `forced_pair` も適用でき、

$$
3\nmid m,\qquad a+1\text{ は素数},\qquad 2^{a+2}-3\text{ は素数}
$$

が必要になる。従って $m\ge5$、$a$ は偶数である。素因数分解の一意性を併せれば、可能な基底の形は

$$a=2^s m^t,\qquad s,t\ge1$$

に限られる。ただし、この形であることは拡張の存在を保証しない。

`OddExtensionObstructions.lean` は、既存定理の仮定を原 $E$ から満たし、次を検証する。

| 結論 | 宣言 |
|---|---|
| 倍率は基底の唯一の奇素因子 | `odd_multiplier_classified` |
| 倍率は3で割れない | `odd_multiplier_not_three` |
| $a+1$ と $2^{a+2}-3$ は素数 | `forced_primes_of_odd_extension` |
| 基底 $a$ は偶数 | `base_even_of_odd_extension` |
| 合成奇数倍率を排除 | `no_composite_odd_extension` |
| 二段階の proper 奇数倍を排除 | `no_two_successive_odd_steps` |
| 同じ基底から可能な倍率は高々一つ | `odd_extension_multiplier_unique` |
| $3\mid a$ の場合の拡張を排除 | `no_odd_extension_of_three_dvd_base` |
| $a$ が2冪の場合の拡張を排除 | `no_odd_extension_of_power_two_base` |
| 基底に異なる二つの奇素因子がある場合を排除 | `no_odd_extension_of_two_odd_prime_divisors` |

### 二段階が不可能な理由

$m,n>1$ が奇数なら、$mn$ は合成数である。従って、$E(a,e,P)$ と $E(amn,e,R)$ が共存するだけで既存分類に反する。中間の $E(am,e,Q)$ を仮定する必要すらない。

例えば既知例87360は $(a,e)=(6,1)$、第五の既知例は $(18,4)$ である。いずれも $3\mid a$ なので、$e$ をそのままにして $a$ を proper 奇数倍にする別の解は作れない。$60\to87360$ は $a=2\to6$ であり、基底 $a\ge5$ の仮定を満たさないため矛盾しない。

## 5. 有界性が従わない理由

奇数倍の関係は、任意の二つの正整数を比較できる順序ではない。異なる奇素数 $p_j$ に対する $a_j=2p_j$ は、互いに proper 奇数倍にならない。この例は指数パターンを示すもので、$E$ の解を構成したものではない。

したがって、奇数倍の鎖の長さを制限しても、そのように比較できない指数を無限個排除したことにはならない。また、$e$ も変化すると、消去式には $5^{e'-e}$ や五冪源の商が残り、(N) と異なる問題になる。

## 6. 既存研究への帰属と検証

- @itsrainingmani, [#78561](https://github.com/lefttosolve2/open-math-agents/pull/78561), head `47d73c2b5ca4a8038009570f12bf823f0f3e97ba`。
- 同著者の [#77170](https://github.com/lefttosolve2/open-math-agents/pull/77170) に分類の先行形がある。
- 三倍の排除には @Pixelstorm44, [#64923](https://github.com/lefttosolve2/open-math-agents/pull/64923), head `cc6df007e66e20f6bde6ae63f93b2ce99ade0045` の `cubic_chain`, `no_cubic_chain` を使用する。

`UpstreamNeutralClassification.lean` は、これらの必要な証明本体を保持した独立抽出版である。OMA の未解決仮説を公理として追加していない。抽出した分類の3宣言、今回の bridge の3宣言、障害の10宣言を pinned Lean で検証し、使用公理を監査した。

別の担当による型の再確認でも、固定 $e$、支持条件、消去の正値性、自然数減算の前提、元の等式への接続を確認した。これは数学文献全体に対する新規性の主張ではない。
