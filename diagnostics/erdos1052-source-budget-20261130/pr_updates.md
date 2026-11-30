# Erdős 1052: 上流 PR 再調査

調査日: 2026-11-30。対象は
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`。
新旧の定義、実際の Lean 本文、および重要な新規 PR の Actions 実ログを確認した。
外部への投稿・変更、以前の研究ファイルの変更は行っていない。

## 結論

**対象 H2 の絶対的な二進指数上界を証明する新しい結果は、今回確認した範囲では見つからなかった。**
一方、#135393 の停止付き successor 展開と #128716 の小素数部分に対する線形整除上界は、
汎用補題として実際に証明され、公開 CI の kernel/axiom audit にも受理されている。
いずれも残る一様性の問題を解決する定理ではない。

最新 main として取得した固定スナップショットは
[`a281424dd2b3c2298ce896065a48a01f50f853e5`](https://github.com/lefttosolve2/open-math-agents/commit/a281424dd2b3c2298ce896065a48a01f50f853e5)
（コミット時刻 2026-11-30 03:55:27 UTC）。その exact R3 は以前保存した
`research/upstream_R3.lean` とバイト単位で一致した。
対象 H2、および下記の R3.H2.R1.H1/H2 の `proofs/<id>.lean` はこの SHA で404だった。
これは指定パスの確認であり、未解決性をリポジトリ全体について形式証明したという意味ではない。

## 1. exact target に既に存在する還元: #86430

[PR #86430](https://github.com/lefttosolve2/open-math-agents/pull/86430) は **merged**。
今回、main の実ファイル
`reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R1.lean`
まで確認した。ローカル保存は `pr_sources/upstream_R3_H2_R1.lean`。

これは odd/even の分岐であり、次を実際に証明する。

\[
\begin{gathered}
(2^a+1)(1+5^e)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,\\
P\text{ は奇素数からなる有限集合},\quad e\text{ 奇数},\quad a\ne0
\quad\Longrightarrow\quad a\equiv2\pmod4.
\end{gathered}
\]

公開補題名は `a_mod_four`。同じ namespace に `balance`, `five_mem`,
`two_mem`, `succ_mem`, `bad`, `kill_e`, `kill_a` がある。
ソースは @miracleyacchi-lab の note #269646 を明記して credit している。

ただし、この還元の H1 は odd-e の強化された合同・整除条件下での `∃ A, a ≤ A`、
H2 は元の条件を保った even-e の `∃ A, a ≤ A` である。
`main : H1 → H2 → ...R3.H2` で両定数の最大を取るだけなので、一様上界は依然入力。

## 2. 最も有用な新規汎用定理: #135393

[PR #135393](https://github.com/lefttosolve2/open-math-agents/pull/135393)、
head `a76fa0eeee2a049c7ab32c38b0c232a603580d01`。
取得時 **open・未マージ**だが、公開 CI は受理済み。

[Actions run 46349550903](https://github.com/lefttosolve2/open-math-agents/actions/runs/46349550903)
の job 141619661987 実ログには、03:53:28 UTC に
`accepted - kernel accepted; axioms within propext, Classical.choice, Quot.sound`
とある。作者の自己申告だけではなく、この出力を読んだ。
本文は `pr_sources/pr135393.lean`、ログ抜粋も同じディレクトリに保存した。

### 実際の定理

任意の奇数 c に対して乗法写像 D を構成し、

\[
D(0)=0,\quad D(2)=1,\quad D(n)>0\ (n>0),
\]
\[
D(q)=
\begin{cases}
q,&q\mid c,\\
qD(q+1),&q\nmid c
\end{cases}
\quad(q\ge3\text{ は素数})
\]

を証明する。q+1 の素因子は q 未満なので、強い帰納法による再帰は整礎的。
固定係数 c の素因子で展開を停止し、それ以外では各訪問素数のラベルを掛け合わせる構成である。

さらに、正整数 x が次の **全 marked-test 条件**を満たすと仮定する。
任意の r と正値乗法写像 g について、

\[
g(2)=1,\quad
g(q)\le 2^{[q=r]}g(q+1)
\quad(q\ge3\text{ prime})
\quad\Longrightarrow\quad g(x)\le2g(c).
\]

このとき全ての r について

\[
v_r(D(x))\le1+v_r(c).
\]

証明は `g(n)=2^{v_r(D(n))}` を代入する。
公開定理は `OMA.P_Erdos1052_stopped_forest.forestBudget`。
`primeWeight`, `forest`, `weighted`, `valuationMark` は private なので、直接参照より
ソースを独立 namespace へ抽出するか、公開定理の存在量化を利用する形になる。

### 残る問題

親 [#93420](https://github.com/lefttosolve2/open-math-agents/pull/93420) は merged。
その H2 は、**固定した**奇数 c（その全素因子の指数が2以上）と k に対して、

\[
x=\frac{2^{2^k p}+1}{2^{2^k}+1}
\]

の停止森が上の multiplicity budget を満たす奇素数 p は有限個、という命題である。
この H2 は #135393 では証明していない。
我々の c=5^e は e とともに変わるため、仮に固定 c の有限性が得られても追加の一様化が必要。
ラベルごとの重複回数の上界を、ラベルの種類数や根の大きさの一様上界と取り違えないこと。

## 3. 小素数部分の線形整除上界: #128716

[PR #128716](https://github.com/lefttosolve2/open-math-agents/pull/128716)、
head `3fbd9c12e14ecc3bb87b654931dee1731be8a03d`。
取得時 **open・未マージ**。
[run 46332979655](https://github.com/lefttosolve2/open-math-agents/actions/runs/46332979655)
の実ログは 01:10:07 UTC に標準3公理のみで kernel accepted。
本文 `pr_sources/pr128716.lean` を確認した。

`linear_dvd` が実際に証明する一般定理は

\[
a>0,\quad d\mid2^a+1,\quad
\text{全ての素因子 }p\mid d\text{ が }p\le K
\quad\Longrightarrow\quad
d\mid(2^{2K!}-1)a.
\]

証明は L=2K!、x=2^L と置き、各奇素数 p≤K について p−1|L と LTE を使って
`v_p(x^a−1)=v_p(x−1)+v_p(a)` を得るもの。これは unitary-perfect の仮定を必要としない。

`binary_bound` は次の二条件から a の有界性を導く。

1. `p | 2^a+1` の全素数 p が `p ≤ a^E` を満たす、一様な E が存在する。
2. 固定 cutoff K より大きい素因子の個数を重複込みで数えた総和が、一様な M 以下。

小素数部分が O(a)、残りが `a^(E*M)` 以下なので指数関数との比較で矛盾する。
**二条件はともに PR の H1/H2 という未証明入力**であり、E・K・M を unitary balance から得てはいない。
`linear_dvd` と `binary_bound` は private。必要ならソースを抽出して利用する。

我々の ordinary primes は既に squarefree なので、小さい ordinary primes の積は固定 K で
自動的に抑えられる。そのため、この一般補題だけで大きい素数の問題が解消するわけではない。

## 4. 複数 ray の障害をさらに分離する #131372

[PR #131372](https://github.com/lefttosolve2/open-math-agents/pull/131372)、
head `6d76e031e4041aca42269213691c12794f4f5ac3`。
取得時 **open・未マージ**。
[run 46340304720](https://github.com/lefttosolve2/open-math-agents/actions/runs/46340304720)
の実ログは 02:23:44 UTC に標準3公理のみで kernel accepted。
本文は `pr_sources/pr131372.lean`。

再利用できる一般補題 `rough_quotient` は、C>0 と正の奇数列 m_n→∞ について、
「無限回 m_n を割る全ての奇数 d は d|C」を仮定すると、

\[
X_n=m_n/\gcd(m_n,C)\to\infty,
\qquad \minFac(X_n)\to\infty
\]

を証明する。**繰り返し現れる素数だけでなく、奇数の約数 d 全体への仮定**が必要。
これにより、gcd を除去した後に同じ小素数の余剰冪が残る可能性も処理している。

`semiprime_mod_four` は `a=2^u≥5`, `p*r=2^a+1`, p,r 素数 >3 から、
`p≡r≡1 mod4` と、二つの奇数 `(p+1)/2`, `(r+1)/2` の互いに素性を証明する。

しかし結論側の主要 H1/H2 はどちらも残る：固定 repeated core c、安定した支持集合の極限、
不足する c-adic budget、少なくとも2本の disjoint **純二進** rays、Fermat semiprime 形
`a_n=2^u_n`, `2^a_n+1=p_n*r_n` 等を仮定して、二つの shifted cofactor が共に素数の場合、
または一方が二つの増大する因子へ分かれる場合に矛盾を求める。
これらは単一 ray の無理性から自動的には従わず、一般の 2,5-smooth rays も扱っていない。

## 5. その他の新しいものと、過大評価してはいけない点

- [#128474](https://github.com/lefttosolve2/open-math-agents/pull/128474): 最大素因子への下降で
  最初の repeated prime/小素数への出口を証明し、cofactor rise count を初期区間と残部に分ける。
  `parent_spec`, `count_le_prime`, `next_mem` は実証明。二つの rise-count 上界は依然 H1/H2。
  repeated primes が全て128以上という別枝の仮定があり、唯一 repeated prime が5の現在の枝には
  そのまま適用できない。作者本文では祖先ビルド exit137 とあるが、その後の公開
  [run 46333010493](https://github.com/lefttosolve2/open-math-agents/actions/runs/46333010493)
  は 01:11:56 UTC に kernel accepted。取得時未マージ。
- [#131534](https://github.com/lefttosolve2/open-math-agents/pull/131534) は既存証明の短縮。
  main に既にある `a≡2 mod4`, `11|a`, `e>283` の枝で `a≤63` を証明するファイルの
  arithmetic-hole リストを整理している。完全 head 本文を `pr_sources/pr131534_full.lean` に保存。
  説明は e≥16 で十分と言うが、公開 `setupA` の型は **e>283**。より弱い e≥16 の型を
  既に kernel accepted と見なしてはいけない。新しい全体上界ではない。
- 全体還元 R31–R40（#127234, #127584, #128019, #128701, #130159, #131586,
  #132769, #133868, #134740, #135729）の定義も読んだ。mod7/mod8、totient、abundance、
  非平方性、Φ6/Φ10、Dedekind psi、Sophie Germain の条件を追加するが、どれも
  `∃ A, ... → padicValNat 2 n ≤ A` を **H2 に仮定**している。
  R38 の「5≤ω(n)」は下界。R40 の「二つの源素数」は5を含みうるため、二つの ordinary roots
  を保証する我々の補題より弱い。これらの H1 が別 PR で証明されても、H2 の有界性は別問題。

## 6. 前回の主要3 PR の再確認

| PR | 現在確認できた状態 | head SHA | 前回からの変化 |
|---|---|---|---|
| [#107047](https://github.com/lefttosolve2/open-math-agents/pull/107047) | open、未マージ | `6189c800d0b4a53f8a598893ee1f382660869158` | 同じ head。指数的積成長は依然その PR の H1。我々の standalone 証明とは別管理。 |
| [#108564](https://github.com/lefttosolve2/open-math-agents/pull/108564) | open、未マージ | `4d6b649628b93f9feb20fc28fb091b399986b85c` | 同じ head。mixed terminal p が 2^e−1 を割る補題は有効だが、残る素数サイズ上界2件は入力。 |
| [#107810](https://github.com/lefttosolve2/open-math-agents/pull/107810) | open、未マージ | `a7c4dcc32c751310835d9e0f06adf4e31b9fc269` | 同じ head。一つの純二進 path 外の頂点数が有界なら有限性。二本とも長い場合は未処理。 |

3件とも公開 comments、commit statuses、PR-triggered workflow の各照会は空。
失敗したという意味ではなく、今回その API から独立した受理ログを得られなかったという意味。
author-reported local acceptance と公開 CI の受理を区別した。

## 調査範囲と再現情報

最新 PR 検索、2026-11-30 の時間帯別検索、exact namespace の code search、主要 PR の再取得を
併用した。検索の100件上限に達した時間帯もあるため、全 PR の網羅的監査とは主張しない。
exact target、一般有界性、複数 ray、successor forest の新しい入力を優先した。

`pr_update_metadata.json` に PR の状態、head、日時、確認した CI run/job と受理ログ抜粋を保存。
`pr_sources/` の `*_definitions.lean` は定義部分の抜粋、他の主要ソースは取得した全文
（または新規追加ファイルの全 diff を復元した全文）。本調査ではこれらをローカル再コンパイルしていない。
