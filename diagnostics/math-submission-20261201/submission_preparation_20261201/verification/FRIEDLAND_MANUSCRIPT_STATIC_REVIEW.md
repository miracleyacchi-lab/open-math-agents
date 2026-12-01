# F01 / F02 提出原稿の定義・仮定・接続の静的レビュー

2026-12-01 UTC。対象は [F01 原稿](../papers/FRIEDLAND_GRID_SUBMISSION.md) と [F02 原稿](../papers/FRIEDLAND_MARKED_RESIDUE_SUBMISSION.md)。元の研究資料を統合し、実際の上流定義と照合した記録である。これは独立した第三者査読、全体の Lean kernel check、文献全体に対する新規性調査の代わりではない。

## 固定した上流

上流 commit は `6e235ef60c6eda226038e53a43595abe1f8640d2`。

- [元の grid module](../source/other_math/upstream/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean)：`SixSliceTensor.Grid.LocalSpan` と `spans_of_cell` の本体を確認した。Git blob は `673c04b5d83642f872bcde896424ac50edd7ae1e`。
- [R3 module](../source/other_math/upstream/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R3.lean)：SHA256 `c66ca82cbd7c1c684f0bf2258cd5c177b375a9b8ce994a70c075d3031ec4fd02`。`HigherPencil.augmented_span_of_annihilator`、`CriticalHigher.Blocks.spans_of_blocks`、`CriticalLastSlice.TwoPlanes.generic_rank_of_witness` の仮定と結論を確認した。
- 元資料の provenance は [grid manifest](../source/other_math/recovered_git/friedland_grid/MANIFEST.json)、[marked manifest](../source/other_math/recovered_git/marked_residue/MANIFEST.json)、各原稿末尾の source に固定した。

## F01：実 grid へ至る証明接続

| 確認点 | 原稿で固定した内容 | 残る形式化 |
|---|---|---|
| `Spans` | 各 rank-one 点の三つの実際の factor variation の和である。 | 元の private 型への識別と再添字付け。 |
| 中心点の共有 | `a₀=p`、`b₀=q`、`c₀=e₀` を要求し、二次元 long-axis base が三等式を満たす。 | base の係数式から元 `Grid.LocalSpan` への証明。 |
| 奇数 d の pair-pair | 2×2×2 と 2×2×3 を long axis 上で直和にする。後者は実際の 12×12 整数行列の right inverse を持つ。 | 任意サイズの直和および arm 添字の同一性。 |
| singleton cross | arm 列が互いに異なる座標列を占め、残る d 行で central map が恒等になる。 | 検証済み抽象座標 action と実 arm 行列との接続。 |
| 同時特殊化 | 同じ許容 coefficient variables 上の非零 determinant polynomials の積を使う。各 block の個別特殊化を同一と仮定しない。 | 任意 block 数に対する係数多項式・積と元 grid witness。 |
| 偶数長軸の増分 | 各 cell の 2×2 determinant は ±1。削減後の arm 像は 2d 個の quotient coordinates の kernel で、center の明示逆写像は 2 で割る。 | quotient の等式、kernel の同定、inverse の任意 d での Lean 証明。 |
| 全体の generic rank | 両族で `a+2dg−2=ad²`、したがって期待階数は正確に `g²`。 | 接続後の tangent witness と元の generic-rank bridge。 |

奇数族の量化は `d≥3` 奇数、`t≥0`、`a=d+2+dt`、`g=d+(t+1)(d²−1)/2`。全 d の二ブロック族は `d≥2`、`t≥1`、`a=2+2dt`、`g=d+t(d²−1)`。いずれも `m=dg`。各 `a≥5` に対する系では、奇数 a に `d=a−2,t=0`、偶数 a に `d=(a−2)/2,t=1` を選ぶ。これは各第一軸に一つの幅を与える主張であり、全幅の square family を閉じない。

元の grid 宣言が **private** である点を原稿へ明記した。別 module から見かけ上の名前を import すれば利用できるとは記述していない。元 statement を保持した合法な同一 compilation unit への接続、または public な橋渡しが必要である。

## F02：restricted tangent から ordinary tangent への接続

| 確認点 | 原稿で固定した内容 | 残る形式化 |
|---|---|---|
| restricted derivative | 全 r 点が第三変分を持ち、m 個の marked 点だけ第一・第二変分を持つ。全 unmarked 点も実際の rank-one product である。 | 具体的係数と上流 annihilator bridge への識別。 |
| パラメータ | `k≥2`、`k≤m≤min(a,b)`、`m=qk+δ`、`q≥1`、`δ∈{0,1}`。 | 自然数・整数・剰余の各 coercion。 |
| 点数 | `r₀=ab−floor(m(a+b−2)/k)`、`r≥r₀`。`r₀≥m` を証明し、`k(ab−r)≤m(a+b−2)` の差は整数と明記。 | floor/ceiling の等式と正値性。 |
| perturbation | `LA(0)=0` から `(A(ε), LA(ε)/ε)` が多項式となり、0 での injectivity から非零 ε を選ぶ。 | 商多項式の構成、0 での derivative 値、ε≠0 での kernel 同一性。 |
| 共通 marked vectors | 全 marked labels に一つの Vandermonde 選択を使い、任意 k 本が独立。 | 任意 block に共通の有限-index Vandermonde。 |
| 内部 square / cross | サイズ k の群と高々一つの k+1 群に分ける。各 missing entry の二つの endpoint と k−2 個の異なる source vectors で消去する。 | modular index、allocation、各座標の derivative 同定。 |
| mixed exterior arms | exterior labels に軸の tag を付ける。先に inner / exterior rectangle を消した後、両向きの arm を同じ積 sample で処理する。 | cross terms の厳密な零化と有限直和。 |
| 全点数 | `m+de+m(m−1)(k−2)/k+ceil(m(k−1)(d+e)/k)=r₀`。余剰点は零 product で追加可能。 | 任意 residue 0/1 の integral count と annihilator 全体の消去。 |
| block gluing | `h≥1`、`mh≤r` により disjoint marks を割り当て、非零 minors の積で共通 x/y を選ぶ。 | 実際の partition と `Fin h × Fin k` から `Fin (kh)` への再添字付け。 |
| generic rank | `3≤a≤b≤kh` と期待 ceiling に等しい r を別に要求する。 | 元 rank bridge に渡す同一 witness。 |

`(k+1)×(k+1)` の異なる marked group 間 cross rectangle は作らない。サイズ k+1 の群が高々一つだからであり、これが residue 0/1 という仮定の使用箇所である。一般残余類、可変 block サイズ、R3.H3 の全対象まで拡大していない。

例の `5×(4t+1)×12t` は `t≥1`。`7×(3t+1)×(6t−3)` は原稿の範囲を保ち **偶数 `t≥4`** とし、`r=14t−7`、`(k,m,h)=(3,7,2t−1)` のすべての count と ordering を明記した。これらを全幅や全 critical formats へ一般化しない。

## 今回直した表現

1. `AB=I` が独立に保証するのは整数可逆性と determinant ±1 である。F01 の determinant の符号を +1 と断言する箇所を取り除き、証明に必要な可逆性に統一した。
2. F02 は点数を r₀ で定義し、減算を整数で解釈する等価な不等式を示した。Lean の `Nat` の切り捨て減算を暗黙に使わない。
3. F01 の private 名、F02 の public bridge、条件付き arithmetic helper、任意パラメータの幾何定理を分けた。
4. 有限体 audit の成功と、任意パラメータの紙上証明と、Lean で受理された小補題を別の証拠として記録した。

## 実際に新たな kernel check を通った範囲

- [lean_other](../lean_other/README.md)：5 modules / 10 declarations。固定した right inverse、非零特殊化の存在、算術 coverage、抽象直積 map など。
- [lean_recovered_extra](../lean_recovered_extra/README.md)：2 modules / 5 public declarations。cross の明示座標 action と第一軸の算術。
- [lean_portfolio](../lean_portfolio/README.md)：別分野の 5,8 coin arithmetic、1 module / 2 declarations。F01/F02 の幾何証明ではない。

この17宣言には意味の重なる ceiling 算術もあり、17個の独立した新数学結果を意味しない。一般 tangent 構成全体の kernel acceptance は未達である。原稿の正確な主張に対応する現行 catalog の proof ID も未確定であるため、F01/F02 は数学レビュー・形式化のための原稿単位とし、既存のより強い target の `OMA.solution` として提出しない。
