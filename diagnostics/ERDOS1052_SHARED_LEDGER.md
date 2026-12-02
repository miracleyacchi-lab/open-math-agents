# Erdős 1052 — 共同研究台帳 / Shared research ledger

**基準日：2026-11-30（JST）｜状態：原 H2 未証明**

自動研究と手動研究の共通入口。正式な対象・数学的主張・証明の適用範囲・検証証拠・次の課題を一元管理する。これは研究記録であり、公式提出ファイルではない。

## 0. 更新ルール

- すべての研究チャットは着手時にこのブランチ上の最新版を読み、対象 H2 の親還元、最新研究ブランチ、コミット、PR、検証ログを照合する。別チャットの結果も照合し、同じ計算や証明を重複実行しない。
- 終了時に、結果の正確な量化・仮定・結論・証明ファイル・コミット SHA・検証コマンド・結果・未解決点を追加する。既存の結果は削除せず、訂正は明記する。競合時は最新版を再取得してマージし、他の研究記録を上書きしない。
- **K** = Lean のカーネル受理が実行ログ／検証記録で報告されている（公式採点とは別）、**M** = 紙上証明／数学的導出（K でない）、**C** = 厳密計算証明書（適用範囲を明記）、**P** = 候補・条件付き・未検証、**O** = 未解決。以前の報告は証拠が揃うまで昇格しない。
- GitHub 書き込みの失敗時は成功と称さない。ローカル差分を残し、次回復旧時に統合する。手動チャットと自動タスクの会話全文が同期されるわけではない。
- Left to Solve の担当変更、返却、公式提出、beat/note を無断で行わない。認証済みの実機操作はユーザーに依頼する。公式 One-file ルールを維持する。既存の担当が別 ID の研究と混在しないようにする。
- 最新の検証記録を過去の固定プロンプトより優先する。ただし元の命題や適用範囲を変更しない。

## 1. 原命題と記号

対象：[Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2)（LEAD の報告あり）。
[上流親還元 PR #42923](https://github.com/lefttosolve2/open-math-agents/pull/42923) はマージ済み（今回 API で確認、2026-11-28 23:08:35 UTC）。
[正確な H2 の型](https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/target_H2.txt)。

n はユニタリ完全数。5 は唯一の平方で割る奇素数。a=v₂(n), e=v₅(n)≥41。P は 2,5 を除く通常素因数集合。親の合同除外すべてに加えて 8∤e を仮定する。

$$n=2^a5^e\prod_{p\in P}p$$
$$ (2^a+1)(5^e+1)\prod_{p\in P}(p+1)=2^{a+1}5^e\prod_{p\in P}p\quad\text{(E)}.$$

**ゴール：** すべての該当 n に共通する有限な絶対定数 A が存在し a≤A。固定 a の有限性、a の下界、個々の指数族の排除、特定分岐の排除ではない。

## 2. 証明・形式検証済みの中核

| ID | 主張（適用範囲を含む） | 状態・証拠 |
|---|---|---|
| K01 | e が奇数なら a≡2 (mod 4)。a=10t,14t などの奇数倍を排除。 | K：11/29 ユーザー実機 14 補題、EXIT_CODE=0 |
| K02 | e 奇数のとき 43∤e 等の素数連鎖排除、通常奇素因数の子への閉包。 | K：同じ14補題。全ての指数を排除するわけではない |
| K03 | e=94t（t 奇数）は不可能。異なる通常素数 p,r の p+1,r+1 は通常素数を共有できず、通常素数の平方は左辺を割れない。 | K：11/29 E94_ISOLATED_LEAN_ACCEPTED、6補題 |
| K04 | (E) の仮定の下で v₅(2^a+1)≤2（125∤2^a+1）。一般の任意の a には成立しない。 | K：PR #50 の検証報告、下記の統合コミットにも SourceFiveCap |
| K05 | IsUnitaryPerfect と唯一の重複奇素数 5 の仮定から偶数性と (E) を導く。通常素数閉包・一意な供給元・厳密な子の下降を構成。 | K：統合コミット 2e097d2, BalanceCore / UnitaryNormalization |
| K06 | 2^a+1 と 5^e+1 をそれぞれ源とする森 D₂,D₅ は互いに素で P=D₂⊔D₅。L=L₂+L₅。 | K：同、ExactBinaryForest / ExactFiveForest |
| K07 | 完全な二進源の森で a>0 かつ葉数 L₂≤2 が可能なのは a∈{1,2,6,10} に限る（明示的実現もあり）。 | K：同、TwoLeafClassification / BinarySourceWitnesses |
| K08 | 実際の (E) で a>0,e≥2,8∤e なら L₂≥3。元の n の仮定へ接続済み。 | K：同、ExactData.three_le_binary_leaves、upstream_H2_three_le_binary_leaves |
| K09 | 実際の (E) で e≥5,8∤e なら L₅≥2。元の n でも L=L₂+L₅≥5。 | K：同、upstream_H2_two_le_five_leaves、upstream_H2_five_le_total_leaves |
| K10 | a>0 のもとで Σ_{p∈P}v₂(p+1)=a。 | K：同、SmallExponentExclusion |

### K01–K04 の参照

- [奇数指数・14補題のブランチ](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/erdos1052-h2-odd-exponent-dyadic-20261129/diagnostics/Erdos1052OddFiveTwoAdic.lean)
- [偶数指数94・6補題](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/erdos1052-h2-odd-exponent-dyadic-20261129/diagnostics/Erdos1052EvenFiveNinetyFour.lean)
- [5進源上界 PR #50](https://github.com/miracleyacchi-lab/open-math-agents/pull/50)
- e=67t（t奇数）の排除は Lucas–Pratt 厳密証明書で報告済みだが、最終 Lean 公理監査の再実行が未確認（P/C）。古い失敗は private 定理の名前監査であり、修正コミット 068ac3507d602927f880837edb18393651c52ea9 を要再検証。
- K01–K03 は今回新たに再実行したわけではなく、ユーザー提供ログに基づく。公式ノート #274223 は補助結果共有の報告であり H2 の DONE ではない。

### K05–K10 の一次証拠

[統合コミット 2e097d213e8b7e4447bcde38f84bdfc2da48dc40](https://github.com/miracleyacchi-lab/open-math-agents/commit/2e097d213e8b7e4447bcde38f84bdfc2da48dc40)：
[README](https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/README.md)、
[verification.json](https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/verification.json)、
[semantic audit](https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/semantic_audit.md)。

今回コミット差分から上記の記録を確認。Lean 4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。22モジュール、72監査宣言、許可公理 propext / Classical.choice / Quot.sound のみと記録されている。これは72個の相異なる新発見という意味ではない。14+6+72 を重複なく合算できない。今回の環境で再ビルドしたという意味でもない。

## 3. 紙上・厳密計算の成果（K と区別）

辺 p→q は通常素数 q|p+1。根は二進源または五進源の通常素因数。葉 ℓ は ℓ+1=2^h5^t (h≥1,t≥0)。記号 D₂,D₅,L₂,L₅ は上記の完全な森に対するもの。

| ID | 成果 | 状態・意義 |
|---|---|---|
| M01 | e=2^s v, s∈{0,1,2}, v奇数に対して五進源の根数 r₅、葉数 L₅≥τ(v)。 | M、円分因子と供給元一意性。L₅=2 なら v は奇素数 |
| M02 | 厳密な Graham 型望遠積恒等式（下記）。 | M、根・分岐補正を含む全森の評価 |
| M03 | 葉の重み h+2t、合計 W に対して W≥(4/3)L^{3/2}−L、L³≤81W²/64。特に L₂³≤81a²/64。 | M、指数 2/3 は未改善 |
| M04 | 二進森の負担 W₂=Σ(h+2t) について a≥24 で a/2<W₂≤a とする先行予算評価。 | M/K の個別範囲は元の予算証明書を照合。圧縮条件は未証明 |
| M05 | 固定された閉包済み集合に対し、残りの素因数を十分大きくすると約数和への追加寄与が 1 に近づく（無限級数による一様尾部）。 | M/C、有限分岐への道。ただし深さの一様上界はない |
| C01 | e=67 の素数 Q の完全 Lucas–Pratt 証明書と Q→7717→17 の矛盾。 | C/M、最終 Lean 監査未確認 |
| C02 | 7∈P、3∈P、各偶奇分岐の追加構造、e≤(a+4)a! 等の先行成果。 | 報告あり。個々の仮定と検証ファイルを再照合してから利用。e の a 依存上界は目標そのものではない |

Graham 恒等式（G:根集合、𝓛:葉集合、Ch(p):子集合、M_p=2^{h_p}5^{t_p}）：

$$F(P)=\prod_{p\in P}\frac{p+1}{p}
=\prod_{g\in G}\left(1-\frac1g\right)
\prod_{\ell\in\mathcal L}\frac{\ell+1}{\ell-1}
\prod_{p\notin\mathcal L}\frac{M_p\prod_{q\in\mathrm{Ch}(p)}(q-1)}{p-1}.$$

各内部補正は (0,1]。正の一様損失は未証明。実際の目標値は
$$F(P)=\frac{2}{(1+2^{-a})(1+5^{-e})}<2.$$
F(P)<2 だけでは矛盾にならない（総約数和比 σ*(n)/n なら 2 未満が矛盾）。

[五進源の詳細](https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/five_source.md)、
[Graham 評価](https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/global_graham.md)、
[圧縮方針の限界](https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/compression_limits.md)。

## 4. 自動研究の履歴（11/29–30、条件付き報告）

以下は自動チャットの研究報告を集約したもの。今回全証明書の再取得・再実行は行えていない。特に必須集合や境界評価の前提が証明されているか、他の枝で利用可能かを監査するまで P/C として扱う。旧報告の「全範囲」は数値切断の外を評価したという意味で、H2 全体の解決ではない。

| 段階 | 報告された成果 | 状態 |
|---|---|---|
| 依存森の構成、固定 (a,e) の支持一意性 | 有限探索から構造解析に移行 | K06 が構造を包含、一意性の形式化範囲は要照合 |
| 奇数 e の葉・経路上界 | 7,19,31,79 等、16 必須素数 | P/C |
| 487 / 1951 分岐 | 61 の供給元の排他性、1951 枝33必須素数 | P/C。排他性は (E) から厳密、存在強制は数値証明書要監査 |
| 1951 枝の強化 | 12703/12799/15991 のうち2個以上、a の条件付き下界 98→134→146→154、通常奇素数49個以上 | P/C。下界であり一様上界ではない |
| 線形計画・乗法位数 | 厳密双対証明書、500万以下の生成元候補、50素数の完全一致枝の排除 | P/C |
| 適応的境界 | 68素数集合を含む候補に対し次の素数 r>227903678 と報告 | P/C |
| 排他的経路・再帰探索 | 同じ68素数候補の r を77個に限定、5+3個の枝を排除、残り69枝 | P/C、他の候補や e の枝は未解決 |
| 偶数 e | e≡2 mod4 で大きな a の合同条件、例外素数 b∈{11,23,29,47,59} と報告 | P/C、e≡4 mod8 も残る |

参照：
[線形計画証明書](https://github.com/miracleyacchi-lab/open-math-agents/commit/90514cce0209bd3be190f6589796b12bb8002b01)、
[生成元制約](https://github.com/miracleyacchi-lab/open-math-agents/commit/81ab975bac4135eff0d0cc6a25317e579fdd08eb)、
[50素数候補の排除記録](https://github.com/miracleyacchi-lab/open-math-agents/commit/bbf713f9509b37ba6a1eccfed49b40efe1c00a54)、
[適応的境界](https://github.com/miracleyacchi-lab/open-math-agents/commit/a78b692e910a4d1025f244ec1fe4f4cdd53e1bb1)、
[77枝の計算](https://github.com/miracleyacchi-lab/open-math-agents/commit/57ba9bbcc24498217344e696e736e2f8b2ebafeb)、
[72枝への更新](https://github.com/miracleyacchi-lab/open-math-agents/commit/43f9df969adb01808235fb7aa75fd6eb2044852b)、
[69枝への更新](https://github.com/miracleyacchi-lab/open-math-agents/commit/cbe0f9b09b06e85f6acb49133e48c5ad27cd16ef)。
これらのリンクは過去の作業報告から採録。各コミット内容の確認が取れ次第更新する。

## 5. 残っている最重要課題（共通バックログ）

| 優先 | 課題 | 完了条件 |
|---|---|---|
| 1 | L₅=2 の無限残余（e=2^s p, p奇素数）。Q=Φ_{2p}(5^{2^s}) が素数、基礎成分以外は一本の完全鎖。 | 全 s=0,1,2 を覆う数学的証明と Lean、または正確に限定された残余。L₅≥3, L≥6 を目標とする |
| 2 | 付値予算・Graham 恒等式から全称 a 上界につながる新機構。W₂≤C(L₂+1)a^θ (θ<1/3) は十分条件に過ぎず未証明。 | すべての適格な実際の素数森に適用可能な定理 |
| 3 | 自動研究の葉/経路・根供給制約を厳密な二森分割と統合。先行証明書の完全性・仮定を再監査。 | 個々の69枝だけでなく全分岐に適用する上界、または有限深さの証明 |
| 4 | e偶数の二層および e奇数の残余全体を処理。 | 元 H2 の仮定を全て保持して一様上界 |
| 5 | 形式化、実機再検証、許可公理監査、公式 One-file への集約。 | 原 H2 そのままの Lean 証明、公式チェッカー受理 |

負の成果：複合数を許した弱い経路モデルで a=3k, x=2^k, q_j=(x²−x)/2^j+1 の長鎖が作れる。このモデルだけでは劣線形の個別・直鎖負担を導けない。ただし実際の素数森や H2 の反例ではない。有限合同除外の列挙だけでも一様上界は保証されない。

## 6. 確認状況と更新履歴

- 2026-11-30：共有台帳初版。GitHub で研究ブランチ一覧、親 PR #42923 のマージ、統合コミット 2e097d2 の差分（README、verification.json、target_H2.txt、semantic audit 等）を取得した。Contents API の一部は HTTP 429 で取得できず、全ブランチの全定理と自動研究の全証明書は未照合。現時点の主要成果の索引であり、全宣言の網羅表ではない。
- 初版の決定：専用ブランチで管理し、証明ブランチと混ぜない。H2 は未証明、正式なリースを更新／変更したとは主張しない。
- 次の更新者：最新の手動研究と自動研究の差分を確認して、重複のない ID を付し、証拠と正確な検証状態を追記する。

## 7. 手動研究の統合：ea0bc1d（2026-11-30）

着手時に台帳 head 4b5b869a7ba5c5808c65e5062f758fc3bcd189bb を取得して照合。
以下は自動研究と重複させないため、直前の手動研究の完成物を登録したもの。

一次証拠：[コミット ea0bc1d7c2c09c41587e92f20c19d76d05c18a5c](https://github.com/miracleyacchi-lab/open-math-agents/commit/ea0bc1d7c2c09c41587e92f20c19d76d05c18a5c)。
親は 2e097d2。研究ブランチ research/erdos1052-five-divisors-forcing-ea0bc1d。
成果の基準パスは diagnostics/erdos1052-five-divisors-forcing-20261130/。

| ID | 正確な主張 | 状態・一次ファイル |
|---|---|---|
| K11 | ExactData a e P, b>0, Odd v, e=b*v から τ(v)≤r₅≤L₅。b=2^s は任意の s でよい。元の IsUnitaryPerfect n と唯一の重複奇素数5から actualFiveLeaves n へ接続。 | K。CyclotomicPackets.lean, FiveDivisorCount.lean, UpstreamDivisorCount.lean。M01 をこの強い範囲で形式化済み |
| K12 | v>1, Odd v, e=2^s*v で L₅≤2 なら v は素数。v が非素数なら L₅≥3。a>0,e≥2,8∤e を加えれば L≥6。また一般に L≥3+τ(v)。 | K。FiveLeafResidual.lean, FiveDivisorCount.lean |
| K13 | ExactData, a>0,e≥2,8∤e から a≥14。元の n の padicValNat 2 に接続。 | K。SmallBinaryLowerBound.lean。上界ではない |
| K14 | 内部頂点 p+1=M Q, R=∏(q−1) の局所有理式 δ=1−ρ=(M(Q−R)−2)/(M Q−2)。リセットは δ≥1/(2q−1)、5進内部頂点は δ≥4/(5q−1)、二子 q,r の分岐は δ≥(q+r−2)/(qr−1)>1/min(q,r)。 | K：局所代数の明示的引数・不等式。GrahamPenalties.lean。全森の恒等式・対数予算への接続は M。葉に正の内部損失を課さない |
| K15 | b∈{1,2,4}, N 偶数、2^h(5^b+1)(2^R−1)=5^b(5^N−1)、4*5^(b−1)∣R、4*5^b∤R は矛盾。付値版は R>0 を明示する。 | K：条件付き算術核。PureFiveChainObstruction.lean。源・完全鎖から式と整除条件を導く接続はこのコミットでは M |
| M06 | e=2^s p, s∈{0,1,2}, p 奇素数、完全素数商 Q=(5^e+1)/(5^(2^s)+1) の残余一子成分が、倍率2だけでメルセンヌ葉に至ることは不可能。 | M+C、核心は K15。five_two_leaf_attack.md, five_two_leaf_check.py。全指数の証明であり有限検索ではない |
| M07 | M06 の残余一子鎖では m=s+v₂(p−1) 段が倍率2で、q_j=1+(Q−1)/2^j。深さ m に純2進内部リセット h≥2 が必須。H_Q≥m+4。成分が3を含まず純2進なら h_reset≥5, H_Q≥m+10。 | M。損失 (2^h−2)/(q_m−1) は小さくなり得るので、一様損失や L₅≥3 を未証明のまま仮定しない |
| C03 | ExactBalance の実際の支持で a≥6,e≥3 なら7∈P（8∤e不要）。H2 必要範囲 a≥14,e≥41,8∤e では13,19,31のうち少なくとも二つ、および19または79が存在。 | M+C。forcing_proof.md, forcing_check.py, forcing_certificates.json。全無限尾部と任意に大きい例外素数βを覆う。Lean 化は未実施。C02の7強制を正確な範囲・証拠付きで確認 |
| C04 | 15素数の欠如ごとの未排除β表。13欠如⇒e≡4 mod8,β=11,19と31が存在。19欠如⇒β=11,13,31,79が存在。 | M+C。同上。既存の親なし3分岐とe≡2 mod4結果の再現を新発見と数えない。個別13,19,31の全場合強制は未達 |
| C05 | 52素数の完全な後続閉包、唯一のβ=11、13欠如、親なし313、(a,c,e)=(182,1,68) の両付値台帳と表示H2指数条件を満たすが、R(14,41)<F(P)<2。29∣2^182+1 なのに29∉P。 | C。forcing_limit_control.py/json。完全源を満たさない緩和例であり、ExactBalance/H2の反例でも非有界性証明でもない |

### 実行検証の範囲

[verification.json](https://github.com/miracleyacchi-lab/open-math-agents/blob/ea0bc1d7c2c09c41587e92f20c19d76d05c18a5c/diagnostics/erdos1052-five-divisors-forcing-20261130/verification.json)、
[AUDIT.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/ea0bc1d7c2c09c41587e92f20c19d76d05c18a5c/diagnostics/erdos1052-five-divisors-forcing-20261130/AUDIT.md)。

Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。
同梱 verify.py を、ERDOS1052_LEAN_BIN=/tmp/erdos1052-runtime/lean-4.33.1-linux/bin、
--mathlib /workspace/scratch/ad552cdbcb96/mathlib で実行。
ローカル .olean を再利用しない新規出力先で29ファイル全てビルド成功。
96個の相異なる宣言に対する公理は propext, Classical.choice, Quot.sound のみ。
四つの整数・有理数検証器は全て exit 0。親22個の Lean ソースは変更なし。
83ファイルの Git blob / manifest / ブランチ先端を読戻し確認。
この96は以前の72を包含する監査数であり、72+96とは数えない。
公式チェッカーに提出・受理されたという主張ではない。

### 訂正・既存課題の更新

- 正しい商の大きさは B^p/(B+1)<Q<B^(p−1)。
- p∣Q−1 から純鎖の葉に伝わるのは ord_p(2)∣r−1。p∣r−1 ではない。
- バックログ1の残余は、倍率2だけの鎖を除外済み。所定位置の純2進リセットを経る完全一子鎖が残る。
- M01 の約数下界は K11 により完成。再度同じ形式化に着手しない。
- 一般の L₅≥3、全称の a≤A、原 H2 は引き続き O。

### 現在の手動研究の担当範囲（phase5）

1. 完全商 Q の最初のリセット以後の算術。個別合同条件の列挙ではなく全指数の構造的排除を狙う。
2. K15 の式から整除条件を導く部分、および完全商の算術式から K15 へ至る接続を Lean 化する。これは既存の τ(v) 形式化とは別の残り。
3. 自動研究の cbe0f9b0 とその依存コミットを読み、68素数・69枝という条件付き範囲を確認し、実際の二森定理・全場合の強制と照合する。自動側の既存有限枝計算は繰り返さない。

終了時に最新台帳を再取得し、この段階の成果・検証・未解決点を追記する。

## 8. 手動・自動研究の終了時統合：4e083ca（2026-11-30）

開始時は head `4b5b869a7ba5c5808c65e5062f758fc3bcd189bb` を読み、
前段の成果を `6fc0b5c8ede118bbda9679f3d6b6004ec0c62096` で統合した。
終了時にも最新版の head と本文を再取得し、同じ `6fc0b5c` であることを確認した上で、この節を追記する。
既存記録を削除せず、予期した head に対する更新で競合を検出する。

今回の証明・監査・証明書の一次証拠：
[コミット 4e083ca04741753b332511a8abee0e0e41d2d3cf](https://github.com/miracleyacchi-lab/open-math-agents/commit/4e083ca04741753b332511a8abee0e0e41d2d3cf)。
親は `ea0bc1d7c2c09c41587e92f20c19d76d05c18a5c`。
ブランチは `research/erdos1052-bounded-exception-integration-4e083ca`。
基準パスは `diagnostics/erdos1052-bounded-exception-integration-20261130/`。

### 新しい成果と正確な検証区分

| ID | 仮定と結論 | 状態・一次ファイル |
|---|---|---|
| K16 | b∈{1,2,4}, N>0 偶数なら `2^h(5^b+1)(2^R−1)=5^b(5^N−1)` は不可能。5進の厳密な整除条件は式から導出する。従って奇数 p>1 と完全商 `Q(5^b+1)=5^(bp)+1` から、全 h,R に対して `Q−1≠2^h(2^R−1)`。p,Q の素数性はこの算術段階には不要。 | K。CompletePureFiveObstruction.lean, CompleteQuotientPureObstruction.lean。K15の追加整除仮定を解消 |
| K17 | `ExactData a e P`, b∈{1,2,4}, 奇数 p>1, e=bp, Ordinary Q と完全商の等式から、実際の五進森に子孫 q と実際の子 z が存在し `q+1≠2z`。源からの所属、実際の下降からの標準形、混合した葉の5進費用0まで導出。一子成分なら例外倍率が少なくとも1個存在。 | K。PureForestQuotientObstruction.lean, MultiplierTwoSourceObstruction.lean。M06の当該接続を完成。分岐成分では非2辺があっても smooth multiplier M≠2 とは限らない。L₅≤2だけから完全な素数商を導く還元は別途必要 |
| K18 | 正の有限列で `2w_i≤w_(i+1)` なら、各項は以前の総和を厳密に上回り、任意の非空な符号付き部分和は非零。 | K。DoublingSignedSums.lean。S-unit 定理全体を形式化したという意味ではない |
| K19 | 奇素数 q に対し `2^(q−1)(q−1)+1` は q で割れ、q より大きいので合成数。従って `f(j+1)+1=2f(j)` を満たす無限の奇素数列は存在しない。 | K。CunninghamRayObstruction.lean。コンパクト性や全森の上界を仮定・追加していない |
| M08 | 固定 b≥1,K≥0。完全商 `(5^b+1)Q=5^e+1` から始まる一子鎖で、内部倍率 `2^h5^t≠2` が K 個なら、e、全倍率、全ての倍率2区間長、終端 `2^r5^u` を含む組は有限通り。各指数の事前上限なし。合成数頂点も許した整数鎖の定理。 | M、初等部はK18、有限代数検算はC。bounded_exception_chains.md, BOUNDED_EXCEPTION_AUDIT.md。ESS Theorem1.1を非退化性を証明して適用。変数数2K+3、使用する直積群の階数4K+5。明示式は解の個数の上界であり最大指数の上界ではない |
| M09 | 全体 P=D₂⊔D₅ の葉数 L(P)、内部頂点で smooth multiplier M(p)≠2 の個数 K(P) を用い、`∀L₀ K₀, ∃A(L₀,K₀), ∀a e P, ExactData a e P → a,e≥1 → L≤L₀ → K≤K₀ → a≤A`。e、倍率、素数、倍率2区間長は全て可変。 | M、最後の素数列排除はK19。BOTH_FORESTS_COMPACTNESS.md, BOTH_FORESTS_COMPACTNESS_AUDIT.md。一様尾部2L₀/B、対角極限、有限極限の偶奇矛盾、有限分岐・例外からの無限倍率2列。数値Aなし。全H2でのL,K上限を証明したものではない |
| C06 | `(E),a≡2 mod4,e>0奇数,103∈P` だけで、明示した26素数はどちらの源も割れない。52ラベルのうち38は位数の層、12は103→13→7の重複供給、2は23/29を経る3の重複供給。前段の103強制を用いると**奇数eのH2全体**に適用。1951・33素数・68素数集合は不要。 | M+C。auto_integration_audit.md, auto_frontier_source_check.py/json。前段のno103 Graham証明書の正確な有理数とハッシュを照合。偶数eの全枝には拡張していない。Lean化は未実施 |
| C07 | 明示された68素数集合 S⊆P を仮定すれば、積から `P∩[1,227903678]=S`。26候補には境界より大きい親が必要。全通常根は3以外この境界より大きい。重み288と74から条件付き a≥290、元H2では e≥79。 | M+C、条件付き。auto_integration_audit.md §7。26は親への接続本数で、異なる親が26個とは限らない。Sの全場合強制、a/eの上界、当該枝全体の排除は未証明 |

M08から、五進二葉残余で e が無限大に向かう族には例外段数も無限大に向かう必要がある。
M09から、実際の解で a_j→∞ なら **L(P_j)+K(P_j)→∞**。葉数が有界なら K(P_j)→∞。
これは全解の構造量を抑えたという結論ではない。

### 自動研究の再現性・適用範囲の確認

`90514cc`, `81ab975`, `bbf713f`, `a78b692`, `57ba9bb`, `43f9df9`, `cbe0f9b` の依存ファイルを照合。
12個の取得ファイルを元のバイト列で保存し、Git blob と SHA-256 を検証した。
出典は `auto_sources/retrieval_provenance.json`。

- cbe0f9b の「残り69枝」は特定68素数集合を含む分岐の報告であり、H2全体を69枝へ還元したものではない。
- pinned wrapperが要求する `owner_chain.py` の SHA-256 は `faf7dece1d23986b8820ac7dc1e2d2a60d01a9cac9383468945c796e98909285`。
  公開されている依存ファイルは `d92b0f54f3c2589e48c93a3ef3f9ac2b0f131b693f4346a4163f918a27159c3f` で不一致。
- 要求された `prior_result.json`, `owner_result.json` は、取得した diagnostics tree 内にはなかった。元ZIPの同一ファイルが必要。
- pinの解除や別内容への差し替えは行っていない。したがって「条件付き69枝残余の報告、同一入力での再実行未確認」とする。数学が偽だと判定したわけではない。
- 前段のGraham探索、自動側の77/72/69枝探索は重複実行しなかった。今回新規に再計算したのは小さな52ラベル証明書とその条件付き積・付値の検算。

### 検証記録と公開物の照合

[verification.json](https://github.com/miracleyacchi-lab/open-math-agents/blob/4e083ca04741753b332511a8abee0e0e41d2d3cf/diagnostics/erdos1052-bounded-exception-integration-20261130/verification.json)、
[AUDIT.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/4e083ca04741753b332511a8abee0e0e41d2d3cf/diagnostics/erdos1052-bounded-exception-integration-20261130/AUDIT.md)、
[README.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/4e083ca04741753b332511a8abee0e0e41d2d3cf/diagnostics/erdos1052-bounded-exception-integration-20261130/README.md)。

実行コマンド：`ERDOS1052_LEAN_BIN=/tmp/erdos1052-runtime/lean-4.33.1-linux/bin python verify.py --mathlib /workspace/scratch/ad552cdbcb96/mathlib`。
Lean4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。

35ソースを新規出力先へ全ビルド、全てexit0。前段29ソースはバイト不変、新規6ソース。
117件の公理出力は115個の相異なる宣言、そのうち新しい名前空間の監査対象は19個。
以前の96個を含む累計であり、96+115とは数えない。使用公理は propext / Classical.choice / Quot.sound のみ。
ローカルの既存 .olean は再利用せず、sorry/admit/新規公理なし。

二つの新規計算器もexit0：一子鎖9,330件、任意符号部分和116,544件、完全商の整数例7件、および源ラベル52件。
整数例を素数森やH2解と称していない。ESSやコンパクト性の全体をLean公理に追加していない。
134ファイル全ての公開Git blobをmanifestと照合し、ブランチ先端を読戻し確認。
これは公式チェッカーの受理や原H2の提出を意味しない。

### 方法上の注意と次回の優先課題

- `BRANCHING_S_UNIT_LIMIT.md`：完全な局所素数木1301→{3,7,31}の生の展開には −64+64=0 が現れる。一子鎖の非退化性を分岐へ無条件に流用しない。項を整理すればこの例の退化は消えるため、S-unit法全体の不可能性やExactBalanceの反例を主張しない。
- 原H2、一般の L₅≥3、全称の a≤A は引き続き **O**。
- K=0の完全商成分排除はK17まで完成。以後は同じ純鎖排除・τ(v)形式化を繰り返さず、K≥1の完全な残余を扱う。
- 次の数学的課題は、両方の森の葉・分岐・例外の増大を、単一解の源供給と収支から制御すること。各損失 (M−2)/(p−1) が小さくなり得るため、例外数だけから損失の発散を仮定しない。
- M09は固定eの分類を経由せず a に届くが、L,Kの一様上限は未証明。条件を外せるまで原目標の解決としない。
- 次回も着手時にこの共有ブランチを再取得し、他研究の更新・担当範囲と照合する。

## 9. 手動研究 phase6 着手（2026-11-30）

開始時に最新 head `5fd3f68773ad04f40ed2f524b1a99bd9ba339ff6` と本文を取得し、4e083ca の成果・検証範囲を確認。前段35 Lean ソースは凍結し、新規作業は別の phase6 に置く。

今回の担当範囲：

1. 葉数だけを有界とした一般の両森で、S-unit 法が例外内部頂点数の有界性まで届くかを調べる。直鎖本数と各鎖の加法欠損項数を区別し、未証明の非退化性や一様な変数数を仮定しない。
2. 一般分岐の最小子・複数子に対する削減ペナルティと、全体の余分な子数 L−r の正確な関係を調べる。素数の相異性だけで逆数和の発散を主張しない。
3. M09 の条件付き a 上界を有限の有理数ギャップと有限 Cunningham 鎖障害から明示化する。極限・部分列を使わない有限回の閾値再帰と、Lean に接続する算術補題を構成する。

今回も原 H2、L 有界から K 有界への全称命題、一般の L₅≥3 は、証明が完了するまで O として保持する。終了時に最新台帳を再取得して、正確な成果・コミット・検証記録を追記する。


## 自動研究追記（2026-11-30）：69分岐の原入力再現と経路上界の改善

対象H2は変更なし。開始時に共通台帳、親PR #42923の正確なH2型、手動研究コミット 4e083ca04741753b332511a8abee0e0e41d2d3cf（35 Leanソース・115相異なる監査宣言）の記録を取得した。手動phase6の葉数・例外数上界およびS-unit研究には重複着手しない。

**C08（既存結果の再現性回復、新規排除ではない）**：§8の自動研究入力欠落を、以前の会話添付 prefix_tree_20261130.zip から回収して解消。owner_chain.py、prior_result.json、owner_result.json の全3 SHA256 pin一致。owner_chain.py の77→72結果と pinned_deep_tree.py の72→69結果をバイト完全一致で再実行。独立子候補列挙 audit_closed.py は3閉鎖木、54節点、51辺で成功。以前の公開GitHub側の入力ハッシュ不一致自体は修復していない。正しい入力は新しい添付ZIPに同梱。旧上界ルーチンの独立形式検証ではない。

**C09（新規、条件付き）**：奇数eの既知68素数集合Sを仮定した枝に限る。C=2498未満の親倍率cは2,5-smoothでu+v奇数。素数候補n>10000には小素数除数がなく、各b∈{2,3,5,7,11}で b^(n−1)≡1 mod n。失敗のみを合成数証明として除外し、通過を素数性とは扱わない。V0(p)=(p+1)/(p−1)、Vd(p)=(p+1)/p × max(1,Cp/(Cp−2), max_{c<Cで適格} V(d−1)(cp−1)) は、従来の鎖分割の仮定の下で任意長の有限経路を上から評価する。有限深さdは実際の経路長制限ではない。旧上界とのminを採用。厳密Fraction計算で深さ4のsmooth-tail候補562→154、69枝すべての上界改善。最小追加素因数の条件付き全体cutoff 3900969649→3121399999（そこでの総約数和比上界約1.999999999732476<2）。ただし以前の生存69枝は既に新cutoff以下なので新規閉鎖0。深さ8、5e12窓拡張、1800節点再帰試行でも追加排除なし。最近接枝 r=2906790499 の上界は依然2を約2.3233e−11上回る。

**P（Lean候補）**：Erdos1052FermatPath.lean の chain_step, high_multiplier。追加公理/sorryなしのソースのみ、Lean/lakeおよびpin環境を発見できずカーネル実行・公理監査なし。115宣言へ加算しない。

一次資料：
- [計算コード commit 47e7dec](https://github.com/miracleyacchi-lab/open-math-agents/commit/47e7dec039cd2e96acb982424f400460feb16399)
- [Lean候補 commit 17979f2](https://github.com/miracleyacchi-lab/open-math-agents/commit/17979f2effb458e070fde640f68e11b6b5f7bff8)
- [cutoff再現 commit 86978f1](https://github.com/miracleyacchi-lab/open-math-agents/commit/86978f1e853425aed02865c8aa9a75b0b20ee8c1)
- [詳細報告 commit cd6d1e1](https://github.com/miracleyacchi-lab/open-math-agents/commit/cd6d1e12aaeeb8c500b430b7cc4c5b48069eedd0)
- 新しい会話添付 replay_fermat_20261130.zip、SHA256 491d5b8b7726f3179adf100f7f629ef515f9a4610aca22794e59cd71f26848a0（回収した元入力、コード、厳密結果、ログ、SHA256SUMS）。

今後は69枝を全H2の候補数と扱わない。局所上界改善が頭打ちであり、手動研究のL,K増大・Graham恒等式・源構造を使った全称的な排除との接続を優先する。原H2の絶対a上界は未証明。担当変更・beat・note・公式提出なし。


## 10. 手動研究の引継ぎ完了：明示上界の全体 Lean 化（2026-11-30）

指定された 4e083ca / 5fd3f6 から続行し、前チャットの phase6 完成ファイルと40ソースの検証記録を回収した。
着手後に最新台帳 head `cacc6bc12953831274c7e6f35611afea09294210` を取得し、自動研究の C08・C09 も照合。
終了前にも同じ head と本文を再取得し、既存の全記録を保持して本節を追記する。

一次証拠：
[証明コミット 1cce877913a7feb6de4df15d19a2cc4767dd21ae](https://github.com/miracleyacchi-lab/open-math-agents/commit/1cce877913a7feb6de4df15d19a2cc4767dd21ae)。
親は `4e083ca04741753b332511a8abee0e0e41d2d3cf`。
ブランチは `research/erdos1052-explicit-forest-bound-1cce877`。
基準パスは `diagnostics/erdos1052-explicit-forest-bound-20261130/`。

### 完成した主定理

$$
N=2L_0+K_0,\quad C(H)=H2^H,\quad D(x)=x^x,\quad
U(H)=64(L_0+1)D(C(H))^2,
$$
$$
H_0=2,\quad H_{i+1}=U(H_i),\qquad A(L_0,K_0)=2C(H_N)^2+4.
$$

| ID | 正確な仮定・結論 | 検証区分・一次ファイル |
|---|---|---|
| K20 | `ExactData a e P`, 実際の全葉数 `E.Ltotal≤L0`, 実際の内部 `M(p)≠2` 頂点数 `E.Ktotal≤K0` から `max a e≤exponentCap L0 K0`。上記 A と同じ関数。正の a,e を明示した版もあり、核の定理はそれ以上の領域で成立。 | **K**。[ExactExplicitBound.lean](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/ExactExplicitBound.lean)。M09の存在定理とphase6紙上明示式を完全形式化。interval forcing / tail / gap を結論仮定として残していない |
| K21 | 元の `IsUnitaryPerfect n` と `∀p,(p.Prime∧p≠2∧p²∣n)↔p=5`、nから直接定義した actualLeaves と actualInternalExceptions の上界から `max(v₂(n),v₅(n))≤A(L0,K0)`。有効な複雑度逸走の選言も証明。 | **K**。[UpstreamExplicitBound.lean](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/UpstreamExplicitBound.lean)。L,Kの上界は追加仮定のまま |
| K22 | 一子倍率語の正奇数intercept β、β<A、`4^K≤3β+1`、完全五進商の4項式 `DAW−DA−Dβ−5^e=1` と全非空部分和の非零性。 | **K**。[InterceptSupport.lean](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/InterceptSupport.lean)。ESSそのものは形式化・公理化しない |
| M10 | 固定 b≥1、完全五進商 `(5^b+1)Q=5^e+1` の一子鎖で、正のβの通常素因数が固定有限集合Sに含まれれば、Kを制限せず全鎖タプルは有限。4変数・群rank=6+|S|。β=0の空鎖はrank3の2変数式で別処理。従って e_j→∞ なら β_jの最大通常素因数→∞。b∈{1,2,4}にも一様。 | **M**、初等部K22。[INTERCEPT_SUPPORT_FINITE.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/INTERCEPT_SUPPORT_FINITE.md)、[独立監査](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/INTERCEPT_INDEPENDENT_AUDIT.md)。ESS Theorem1.1を一次論文で照合。解の個数上界を高さ上界に読み替えない |
| K23 | 分岐ごとの選択子以外の集合 E_p が互いに素で、局所 `ρ_p<∏_{q∈E_p}(1−1/q)` のとき、非空分岐集合Bについて `Σ_B(1−ρ_p)>1−∏_{q∈E}(1−1/q)`。さらに X>1、N_E(X)=|E∩[1,X]| なら `Σ_B(1−ρ_p)>1−(1−1/X)^N≥N/(X+N)`。 | **K**：明示した局所条件・有限集合条件の下の一般有理式。[BranchDefectAggregation.lean](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/BranchDefectAggregation.lean)。次数上限不要。実際の森では |E|=L−r |
| M11 | K23と実際の全森のGraham恒等式から、`1−(1−1/X)^N_E(X)≥log(Uκ R_G/F(P))` は不可能条件。残りH2範囲では右辺<53/100を使用可。 | **M**、有限代数はK23。[BRANCH_DEFECT_AGGREGATION.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/BRANCH_DEFECT_AGGREGATION.md)。葉数だけからN_E(X)の下界は導けない |

### 主定理が実際の両森に届くことの検証

- allForest.nodes=P、子はp+1の全通常素因数。供給一意性を元の(E)から使用。
- Ktotalは**内部**M≠2だけを数える。葉や分岐M=2をKに混入しない。
- critical集合は葉・分岐・内部例外の合併で、実際に個数≤2L+Kを証明。
- 純倍率2鎖の長さと高さを、有限下降およびchecked Cunningham算術から導出。
- 上方誘導森の葉数が増えないこと、選択子への単射、有限和から実際の逆数tail≤2L/Tを導出。
- finite product inequalityで積tail≤4L/Tを導出。対数・極限・無限級数は不使用。
- 両方の源に一様な有理数ギャップと実際のprefix分母≤C^Cを証明。eの事前上限なし。
- cutoff forcingとN+1個の互いに素な区間の有限数え上げまで接続。
- 詳細：[EXPLICIT_FINITE_BOUND.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/EXPLICIT_FINITE_BOUND.md)、[semantic audit](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/FINITE_BOUND_SEMANTIC_AUDIT.md)、[bridge audit](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/TASK3_BRIDGES_AUDIT.md)。

### 実行した統合検証と公開物

[verification.json](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/verification.json)、[fresh_build.log](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/fresh_build.log)、[AUDIT.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/AUDIT.md)。

Lean4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。
`ERDOS1052_LEAN_BIN=/tmp/erdos1052-runtime/lean-4.33.1-linux/bin python verify.py --mathlib /workspace/scratch/ad552cdbcb96/mathlib` を実行。
新規出力先で **50 Leanソース全てexit0**。前段40ソース（そのうち4e083caの35ソース）をバイト不変で保持、今回新規10ソース。
202件の公理出力は **200個の相異なる監査宣言**。140に対する新規60であり、過去の累計と足し合わせない。
許可公理 propext / Classical.choice / Quot.sound のみ。ローカル既存olean再利用なし、sorry/admit/新規公理なし。
[MANIFEST.json](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/MANIFEST.json)と照合して **206ファイルの公開Git blobを全件一致**確認、研究ブランチ先端も読戻し確認。

### 自動側との同期と残る正確な課題

C08の正しい入力回収とbyte-identical replayの報告を保持する。以前の「原入力欠落」は現在の未解決障害として繰り返さない。
ただし今回その探索は再実行しておらず、69枝は依然として既知68素数集合を仮定した条件付き範囲である。
今回の200宣言には自動側の未ビルド候補を追加していない。

- **O**：一般の実際の両森における `∀L0 ∃K0, L≤L0⇒K≤K0`。M10のβ支持条件を葉数だけから導くことも未証明。
- **O**：L→∞の排除。`Σ(d_p−1)=L−r` は分岐個数の上界を与え、下界ではない。distinct primesだけでは正の一様逆数和下界がない。
- **O**：原H2の全称a上界、一般のL5≥3。
- K20/K21の**条件付き明示上界そのものの形式化は完了**。これを原H2の無条件解決と同一視しない。
- 次は、βに現れる大きな通常素因数を完全な両源の供給と結びつける定理、またはroot/extra-child集合の一定範囲内占有を強制する源算術を狙う。有限合同除外を増やすだけの作業に戻さない。
- 公式担当変更、beat/note、H2提出、上流PRは行っていない。


## 11. 手動研究 phase8：分岐 S-unit 有限性と一様尾部（2026-11-30）

着手時に head `287644f9f530c35fcdb5c27acb7f9e14fd6793d6` を読み、前段の全成果と自動側 C08/C09 を確認した。
終了時にも最新の台帳本文を再取得し、同じ blob `b4cd1dd280c8e928a3835e36eb4cdc795f6d8367` であることを確認。
既存内容を全て保持し、Contents API の旧 blob SHA による競合検出付きで追記する。

一次証拠：[証明コミット 26c29e860ecabbe4c17f503d67c9d5a238317887](https://github.com/miracleyacchi-lab/open-math-agents/commit/26c29e860ecabbe4c17f503d67c9d5a238317887)。
親は `1cce877913a7feb6de4df15d19a2cc4767dd21ae`。
ブランチは `research/erdos1052-intercept-support-forest-26c29e8`。
基準パスは `diagnostics/erdos1052-intercept-support-forest-20261130/`。
[README](https://github.com/miracleyacchi-lab/open-math-agents/blob/26c29e860ecabbe4c17f503d67c9d5a238317887/diagnostics/erdos1052-intercept-support-forest-20261130/README.md)、[検証記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/26c29e860ecabbe4c17f503d67c9d5a238317887/diagnostics/erdos1052-intercept-support-forest-20261130/verification.json)、[監査](https://github.com/miracleyacchi-lab/open-math-agents/blob/26c29e860ecabbe4c17f503d67c9d5a238317887/diagnostics/erdos1052-intercept-support-forest-20261130/AUDIT.md)。

### 新しい定理と厳密な適用範囲

| ID | 仮定と結論 | 状態・一次ファイル |
|---|---|---|
| M12 | 固定 L0 と固定有限通常素数集合 S。実際の ExactData a e P、a,e≥1、L≤L0 に加え、全 canonical 圧縮一子区間の正の intercept β の通常素因数が S に入るなら、(a,e,P) は有限通り。従って K も有界。任意の分岐、両完全源、可変の全倍率・区間長を含む。 | **M**。[BOUNDED_LEAF_INTERCEPT_SUPPORT.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/26c29e860ecabbe4c17f503d67c9d5a238317887/diagnostics/erdos1052-intercept-support-forest-20261130/BOUNDED_LEAF_INTERCEPT_SUPPORT.md)。raw 展開の非退化性を仮定せず、最小零部分和→ESS の有限比テンプレート→全実数での正値乗法補間により源指数を固定。独立二重監査受理。ESS 全体および最終有限性定理を Lean 化した主張ではない |
| M13 | J(P) を全圧縮 intercept の最大通常素因数（β=0 または通常素因数なしは1）とする。固定 L0 の実際の正指数解クラスで、K の一様有界性と J の一様有界性は同値。K≤K0 から J≤5^{A(L0,K0)}+1。系列では L≤L0 の下で K_j→∞ iff J_j→∞。従って max(a_j,e_j)→∞ なら J_j→∞。 | **M**。同ノート §§9–9.2。逆方向は M12、順方向は既存 K20 と β<A_segment<q_segment≤max(2^a+1,5^e+1)。どちらの一様有界性も葉数だけからは未証明 |
| K24 | 全実数上の連続非零関数の正値保持、積の各因子への正値伝播、正値指数単項式差の傾き一致、単項式=単項式+正定数の傾き0、同一端点比の傾き一致、零和ブロックの全実数保存。加えて β とその約数の源高上界の自然数補題。 | **K**。PositiveMonomialRigidity.lean（9監査宣言）、InterceptPrimeCap.lean（4）。canonical skeleton / ESS / M12 の全接続は M と区別 |
| K25 | 全ての ExactData a e P と m≥0 について、Σ_{p∈P,p>2^m}1/p≤[2(m+1)^2+4]/2^m、F(P)−F(P≤2^m)≤[4(m+1)^2+8]/2^m。L,K 上界や外部尾部仮定なし。実際の葉の factorization と指数対への単射まで導出。 | **K**。SmoothLeafTail.lean、SmoothGridTail.lean、ActualSmoothTail.lean。概念的な smooth-leaf tail は既存 global_graham §4/M05 の系であり、新規性は有限の明示式と実森への完全 Lean 接続 |
| K26 | 既存の δ_p=1−ρ_p を正確に保ち、δ_p≤Σ_{q∈C(p)}1/q。全子が2^mより大きい実際の頂点集合の総δは K25 の一様尾部以下。cutoff=2^{2n+8} なら reciprocal tail / 対応する高子総δ≤2^{-n}。 | **K**。GrahamPenaltyTail.lean、SmoothTailModulus.lean。一般の形式的不等式は葉の負のδも許す。「非負の損失」と解釈する時は内部頂点または分岐に限定。最小子下界と両立し、巨大子だけを持つ分岐数から一様正損失を導かない |
| K27 | S_m=P∩[1,2^m], D_m=∏_{p∈S_m}p, ε_m=[4(m+1)^2+8]/2^m とすると、1/(4D_m²)≤ε_m+2^{1−a} および同 e 版。m≤max(a,e) なら 2^m≤[16(m+1)^2+40]D_m²。 | **K**。UniformTailExclusion.lean。全実 prefix と両源の gap から導出。選択部分集合にすり替えない。D_m も増え得るため絶対指数上界ではない |
| K28 | Q+β=A(W−1), A=2^H5^T, W=2^r5^u≥4, 0≤β<A, (5^b+1)Q=5^e+1, r≥1,b<e の完全商算術で 2β<Q, T+u+b<e。β>0,Q 素数なら β と5^e+1の共通素数は固定5^b+1を割る。b>0,5∤(W−1) なら v5((5^b+1)β+1)=T。先頭純2区間m後の純2リセット2^h,h≥2の affine identity から v2(β+1)=m+1。 | **K**。InterceptSourceArithmetic.lean。式・素数性・正値等の必要仮定は各宣言に明示。紙上で実鎖の affine identity と結ぶ。絶対 K/β-support 上界ではない |

M12 の新機構では、素数ラベルを S-unit と置いていない。群は固定 G=<2,5,S>、零和ブロックの正規化後の直積階数は (2+|S|)(block_size−1)。
二点の補間が全実数で源式を保つことから、根と全子の正値性を証明する。補間点の整数性・素数性・ExactBalance は要求しない。
上から正値性、下から単項式形を伝播し、源の +1 が変動方向を排除する。
ESS が直接与えるのは比の種類の有限性であり、指数の数値的高さ上界ではない。

K28 には実際の control ExactData(18,4) も含む：
P={3,7,11,13,19,37,79,109,157,313}、109→11→3 の intercept は11。
11 は実際の内部頂点で、両完全源を割らない。e=4 は H2 の e≥41 の外、根109は二進源で、五進完全商例ではない。
従って「intercept 素因数は常に源の根」という一般推論はできないが、H2 の反例とはしていない。

### 完全な検証・公開照合

同梱 verify.py を Lean4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` で実行。
コマンドは `ERDOS1052_LEAN_BIN=/tmp/erdos1052-runtime/lean-4.33.1-linux/bin python verify.py --mathlib /workspace/scratch/ad552cdbcb96/mathlib`。

- 59 Lean ソースを新しい出力先で全ビルド、全て exit0。親50ソースの SHA256 は不変。
- 248件の公理出力、246個の相異なる監査宣言。そのうち今回新規46。前段200を含む累計であり加算しない。
- propext / Classical.choice / Quot.sound のみ、sorry/admit/新規公理なし、新規9ファイルに警告なし。
- 既存のローカル proof olean は再利用せず、pinned Mathlib のみ再利用。
- M12/M13 と解析補題は task3 と root が独立監査。tail/gap/penalty の6モジュールは task1 が独立意味監査。監査ファイルのハッシュを最終成果物と一致確認。
- [MANIFEST.json](https://github.com/miracleyacchi-lab/open-math-agents/blob/26c29e860ecabbe4c17f503d67c9d5a238317887/diagnostics/erdos1052-intercept-support-forest-20261130/MANIFEST.json) を含む **244公開ファイルの Git blob を全件一致**確認。研究ブランチ先端、主証明文書、verification.json も公開コミットから読戻し確認。
- 上記は公式チェッカーの受理ではない。公式担当変更、beat/note、H2提出、上流PRなし。

### 残る壁と次の担当範囲

1. **O**：葉数だけから K 有界。今回、固定葉数クラスで「J の一様有界性」と厳密に同値化できたが、J の固定支持は未証明。完全源算術により大きな intercept 素因数を制御する必要がある。
2. **O**：L→∞の排除。K26 は最小子が大きい分岐の総ペナルティが一様に小さいことを示す。増えた root/extra-child の一定範囲内占有を源算術から強制する機構が必要。
3. **O**：原H2の絶対 a 上界、一般の L5≥3。K20/K21 の条件付き明示上界は完成済みで再証明不要。
4. 自動側 C08/C09 と条件付き69枝の範囲を保持。元入力不足は解消済みの記録を尊重し、今回は探索を再実行していない。

## 12. 手動研究 phase9：正 S-unit 加法長と境界根の有限拡張（2026-11-30）

対象は引き続き原 H2
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`。
親証明コミットは `26c29e860ecabbe4c17f503d67c9d5a238317887`。

- 新証明コミット：[378456cea23de1fc2c0374bb6c5925e84e9a35de](https://github.com/miracleyacchi-lab/open-math-agents/commit/378456cea23de1fc2c0374bb6c5925e84e9a35de)。
- 研究ブランチ：`research/erdos1052-triangular-boundary-378456c`。
- 成果物：[README](https://github.com/miracleyacchi-lab/open-math-agents/blob/378456cea23de1fc2c0374bb6c5925e84e9a35de/diagnostics/erdos1052-triangular-boundary-20261130/README.md)。
- **原 H2、無条件の L 有界 ⇒ K 有界、および L→∞ 排除は未解決。** K20/K21 の明示 A(L0,K0) は継承し、既存59 Leanソースはすべて不変。

### M14：三角型の正係数多項式 intercept 条件で一般分岐有限性

**M（紙上証明・独立監査済み）**。固定 L0,R0,T0,D0 と固定有限普通素数集合 S を取る。実際の両源解で L≤L0、全分岐と葉に加えた unary marks≤R0 とし、分割後の全非空区間の β が

    β_v = Σ_(ν≤s_v) u_(vν) ∏_ℓ ℓ^(d_(vνℓ)),
    s_v≤T0, Σ_ℓ d_(vνℓ)≤D0, u_(vν)∈G=<2,5,S>

と記述でき、参照する retained top/bottom label ℓ は実素数値で q_v より厳密に小さいとする。この追加証明条件の下で (a,e,P) 全体は有限。β 自身の素数支持を固定する必要はない。

空区間 q=z を先に同定し、全 distinct q/z の素数値順で依存関係を消去する。普通素数ラベルは S-unit 変数に置かない。有限個の polynomial patterns、最小零和 block、固定群 G^(block_size−1) の ESS により ratio template が有限。全実数補間上、全ラベルが非負の配置なら完全源から下降伝播して全ラベルが正となる。正値領域が非空の開閉集合であるため全実数直線で正値性が成立する。有限正単項和に対する剛性を小さいラベル順で適用し、各 template で両源指数を固定する。

普通 intercept 因子が retained actual labels に含まれる場合も、分割後の全区間を覆う bounded closed marking と総重複度上界があれば適用可能。単なる「因子が P 内にある」という仮定から、その marking を推論していない。局所素数鎖 63463→7933→3967→31 は full β=25 だが、7933で切ると下 β=3 となり、分割による支持保存が一般に偽であることを示す。この鎖自体を両源解とは主張しない。

主文書：[TRIANGULAR_INTERCEPT_CRITERION.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/378456cea23de1fc2c0374bb6c5925e84e9a35de/diagnostics/erdos1052-triangular-boundary-20261130/TRIANGULAR_INTERCEPT_CRITERION.md)。最終 SHA256 は `a297367cc876f54005bf4b907690612b8b6f77cf06973aefc522347e98ca63c7`。全体定理と外部 ESS 入力の Lean 化は未実施。

### M15：正 S-unit 加法長と二進 intercept weight の厳密な同値化

**M（M14の系・独立監査済み）**。R0=D0=0 とすれば、固定葉数上界の下で各 canonical β が固定 G の正元の高々 T0 個の和であるだけで実解全体は有限。T0=0 は max(1,T0) で処理する。β の普通素因数支持は仮定しない。

    W2(P) = max_(canonical segments v) wt2(β_v), wt2(0)=0

と置くと、二進展開が正の2冪の和を与えるため、固定 L0 の実解クラスで

    K の一様有界性 ⇔ W2 の一様有界性。

また L(P_j)≤L0 の任意の実解列について

    K(P_j)→∞ ⇔ W2(P_j)→∞。

各固定 digit cap のクラスが有限なので、部分列上の非有界性だけでなく列全体の発散が成立する。逆方向には既存 A から β<q≤5^A+1≤2^(3A+1)、従って W2≤3A+1 を使う。さらに、任意の固定 G に対し最大の最小正 G-unit 加法長も発散する。A∈G による正規化は ell_G(β/A)=ell_G(β) を満たす。

葉数だけから W2 や加法長を有界にする証明はない。binary run 数の有界性は符号付き表示になるため、この正値性の系からは結論していない。M13 の素因数支持 J の逃避条件に、これらの加法的複雑さの逃避条件が加わった。

### K29：実 prefix の正確な既約根積と両源 completion

**K（Lean checked）**。S_T=P∩[1,T]、その根集合 R_T、D_T=∏_(r∈R_T)r、N_T=∏_(p∈S_T)M_p=2^(Σh_p)5^(Σt_p) とすると、完全子集合の一意消去から

    F(S_T)=N_T/D_T, gcd(N_T,D_T)=1。

D_T は全 prefix 素数積の代わりに使える正確な既約分母。境界集合 B_T={q≤T:∃p>T,q∈C(p)} に対し、R_T は見えている完全源の真の根と B_T の disjoint union。
U_T=P\S_T に対する完全な残余式は

    (2^a+1)(5^e+1) N_T ∏_(p∈U_T)(p+1)
      =2^(a+1)5^e D_T ∏_(p∈U_T)p。

上方森を unary と仮定せず、普通因子を落としていない。
`ExactPrefixRootProduct.lean` 6宣言、`ExactPrefixCompletion.lean` 6宣言。

### K30：根積必要条件と、追加仮定のない有限境界拡張

**K（Lean checked）**。一様 tail と K29 の既約分母により、L/K の上界なしで

    m≤max(a,e) ⇒ 2^m≤[16(m+1)^2+40] D_(2^m)^2,
    m≤min(a,e) ⇒ 2^m≤[4(m+1)^2+12] D_(2^m)。

さらに k(D)=2D^2+16, U(D)=2^k(D) と置けば、全実 prefix について

    S_(U(D_H)) ⊆ S_H ⇒ max(a,e)<k(D_H),

従って

    max(a,e)≥k(D_H)
      ⇒ ∃p∈P, H<p≤U(D_H) ∧ C(p)⊆B_H。

**H≤U(D_H) は入力仮定ではない。** 包含版と比の単調性で不要と判明し、最終 Lean 定理から除去済み。最小新頂点の全子は旧境界根であり、新 smooth leaf または既存境界根への有限範囲の attachment が必要になる。新頂点は unary の場合もあり、葉数増加は強制しない。

更新時には D_old=QC、p+1=MQ として D_new=M D_old−C、N_new=M N_old、(2D−N)_new=M(2D−N)_old−2C。D と C の大きさ・素因数支持は更新のたびに変わり得るので、全過程の有限終了や L 有界性は出ていない。
`PrefixRootCertificates.lean` 8宣言、`PrefixResolution.lean` 9宣言。
主文書：[EXACT_PREFIX_ROOT_COMPLETION.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/378456cea23de1fc2c0374bb6c5925e84e9a35de/diagnostics/erdos1052-triangular-boundary-20261130/EXACT_PREFIX_ROOT_COMPLETION.md)。

### K31：全実数正値性の解析核と完全支持の一意性

**K（Lean checked）**。`TriangularPositiveCore.lean` の3補題は、有限連続関数族の非負境界条件から全実数正値性を導くこと、および正の指数単項式から有限個の正単項式を引いたものが常に正なら全傾きが等しいことを検証。`SourceSupportUniqueness.lean` の4補題は既存 complete reachability から (a,e) ごとの P の一意性と、各源成分が自分の源指数のみで決まることを検証。ESS や M14/M15 の全体定理を axiom として追加していない。

### M16：固定支持における解の個数の明示評価

**M（紙上証明・独立監査済み）**。M12 の同じ固定支持 S、L0≥1 のクラスで N=2L0、T=3^N+2、d=2+|S| とすれば、実解 triple 数は

    3N[4(N+1)]^N T^(2T) 3^[T(6T)^(3T)(dT+1)]

以下。raw source term 数、partition 数、両式合計の block 数≤T、ESS の正しい直積階数、template内の指数対一意性と K31 の P 一意性から導く。これは解数評価であり、最大 a/e がこの値以下になることは示していない。群を解ごとに変えた無限和集合の評価でもない。
主文書：[QUANTITATIVE_FIXED_SUPPORT_COUNT.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/378456cea23de1fc2c0374bb6c5925e84e9a35de/diagnostics/erdos1052-triangular-boundary-20261130/QUANTITATIVE_FIXED_SUPPORT_COUNT.md)。

### K32 / M17：完全 dyadic 鎖の bitIndices と有効な例外増大率

**K32（Lean checked）**。Path は全内部方程式 q_i+1=2^(h_i)q_(i+1) を保持し、終端 z+1=2^r を明示する。h_i≥1、s_j=Σ_(i<j)h_i、H=s_n として

    (2^(H+r)−Q).bitIndices = [s_0,...,s_n],
    K = 連続する bitIndices 間の gap>1 の個数。

`DyadicChainDigits.lean` 11宣言。素数性はこの算術 identity の仮定でも結論でもない。R=H+r を canonical binary length と同定する紙上部分では r≥2 が必須。

**M17（紙上証明）**。Q=(5^(bp)+1)/(5^b+1)、b∈{1,2,4}、p≥3奇数、e=bp の完全 dyadic arithmetic path では Q≡1 mod4、Qのone-run数=K+2。k=wt2(5^b+1)∈{2,3,5} とし、符号付き2冪の carry/borrow を明示的に扱うと DC_2(5^e+1)≤4k(K+2)−1。
Bugeaud–Cipu–Mignotte Theorem3.1 を N=5^e+1>32 に適用し、DC_5(N)=2 と合わせて

    K≥( [log log(5^e+1)/(log log log(5^e+1)+C)]−2 )/(4k)−2,

従って十分大きい e では K≥c_b log e/log log e（有効に計算可能な正定数）を得る。C の数値評価は行っていない。これは必要な例外数の下界であり、例外発散排除や全中間項の素数性を示すものではない。

実葉が2^r5^u−1、u>0なら K_ar(Q)=K_internal+1_(r≥2)+K_ar(5^u) となるため、uが変動する場合は下界を実内部Kだけへ転用できない。内部倍率に5を含む場合も別扱い。既存mod15/h≡1 mod4の結果は新規扱いせず継承と明記。
主文書：[DYADIC_CHAIN_DIGITS.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/378456cea23de1fc2c0374bb6c5925e84e9a35de/diagnostics/erdos1052-triangular-boundary-20261130/DYADIC_CHAIN_DIGITS.md)。外部一次資料：https://irma.math.unistra.fr/~bugeaud/travaux/Ribfinal1.pdf （Theorem3.1、印刷p3）。

### C10：phase8整数ブロック模型の K 表記訂正

旧 `UNIFORM_SMOOTH_TAIL.md` §6 の「内部例外1」は表示された block-edge coefficient に対する **K_block=1**。原問題の K(P) と同一ではない。129→65 では129+1=2·65だが、最大smooth因子は10。表示内部ラベルで数値smooth因子≠2を数えると1+floor(N/4)であり、これも valid prime forest の K(P) ではない。模型は複合数ブロックを含む。

新成果物で注記訂正し、旧文を `PRIOR_PHASE8_UNIFORM_SMOOTH_TAIL.md` として保存。有限 telescoping と limit2 は正しく、実森の Lean tail 定理や M12 に変更はない。

### 統合検証と公開確認

- Lean4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。
- **全66 Leanファイル fresh build 成功**。継承59ファイルの SHA256 はすべて一致、新規7ファイル。
- **新規47宣言、累計293 distinct declarations、295 raw axiom reports**。公理は標準 `propext`, `Classical.choice`, `Quot.sound` の部分集合のみ。新規ソースにwarningなし、sorry/admit/追加axiomなし。
- 既存ローカルproof oleanは再利用せず、pinned Mathlibのみ再利用。全ファイルの記録コンパイル時間合計121.949秒。
- M14/M15 は root と task3、M16 は task1/task2、prefix4モジュールは root/task1、dyadic紙上橋は root が独立監査。境界仮定や混合終端に関する修正を最終版へ反映済み。
- 一次定理ESS1.1とdigit-change3.1は紙上引用として使用し、Lean axiomにはしていない。
- [verification.json](https://github.com/miracleyacchi-lab/open-math-agents/blob/378456cea23de1fc2c0374bb6c5925e84e9a35de/diagnostics/erdos1052-triangular-boundary-20261130/verification.json)、[AUDIT.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/378456cea23de1fc2c0374bb6c5925e84e9a35de/diagnostics/erdos1052-triangular-boundary-20261130/AUDIT.md)、MANIFEST.json を保存。
- **282公開ファイルの Git blob 全件一致**、研究ブランチ先端、主証明文書、verification.json を公開コミットから読戻し確認。
- 公式チェッカーへの提出・担当変更・lease/beat/note・上流PRなし。自動側C08/C09と条件付き69枝の範囲を保持し、今回は探索を再実行していない。

### 未解決事項と引継ぎ

1. **O**：葉数だけから K 有界。M15により、正S-unit加法長または W2 を完全源算術から有界化することが厳密な次目標になった。M14の bounded triangular certificate を一様に構成することでも十分。
2. **O**：L→∞ 排除。K30は全固定prefixに有限の次拡張を強制するが、D_Hと残存根cofactorが更新され続ける可能性を排除していない。
3. **O**：原H2の絶対a上界と一般L5≥3。K20/K21の条件付き明示上界は完成済みで再証明不要。M17の増大下界をK上界と取り違えないこと。

## 13. 自動研究：部分森の付値付きギャップと二源別評価（2026-11-30）

開始時の台帳 blob: 546c837deb97fd84fcb934e98a893074afb6d161。親 PR #42923 のマージと原 H2 の正確な型を API で再確認。手動研究の phase8 (26c29e860ecabbe4c17f503d67c9d5a238317887) の K25（全森の一様尾部）・K27（全 prefix の無重み有理数ギャップ）と照合した。開始時点の59ファイル・246監査宣言は今回再実行していない。終了時の再取得で手動 phase9（378456cea23de1fc2c0374bb6c5925e84e9a35de、66ファイル・293監査宣言）を確認した。K29が既約分母への約分を既にLean化し、K30が無重みの根積必要条件・有限境界拡張を証明済みであるため、それらは新規成果に数えない。今回の追加は分子の d と正の約数 G を保存する重み付きギャップ、および二源別のtransfer付き評価とその厳密検算である。

**M（紙上証明、既存 K25/K27 の強化）**。正指数の ExactData(a,e,P) から、子に関して閉じた任意の S⊆P を取る。C は S 内の全通常子、R=∏(S\C)、u=Σ_S v₂(p+1)、v=Σ_S v₅(p+1)、B=2^u5^v。供給一意性・全子閉包から内部素数がすべて約分され、F(S)=B/R は既約（R は10と互いに素）。R の根は部分森の根で、源根とは限らない。u≤a、v≤e。実際の cutoff S=P∩[1,2^m] に適用する。

d=2R−B>0。正整数 z に対して 2z/(z+1)>B/R、正整数 G が B と dz を割るとき、

    2z/(z+1)−B/R ≥ dG/(4R²).

証明：N=dz−B=d(z+1)−2R は正の G の倍数、従って N≥G。ギャップは N/[R(z+1)]。d(z+1)≥4R なら N≥d(z+1)/2 からギャップ≥d/(2R)≥dG/(4R²)（G≤B<2R）。そうでなければ z+1<4R/d と N≥G を使う。任意の正 a,e に対し z=2^a,G=2^u、または z=5^e,G=5^v（S非空なら G=2·5^v も可：B,d は偶数）を適用。ε_m=[4(m+1)²+8]/2^m とすれば、

    d·2^u/(4R²) ≤ ε_m+2/5^e,
    d·2·5^v/(4R²) ≤ ε_m+2^(1−a) (S非空).

したがって適切な側の指数が m 以上なら dG·2^m≤4R²[4(m+1)²+10]。従来の K27 の 1/(4D²), D=∏S を上回る下界。両指数≥mなら d/R≤ε_m+4/2^m も成立（2−F(P)≤2(2^(−a)+5^(−e))）。R 自体の一様上界は示していない。

**M（二源別の transfer 付きギャップ）**。既存の X=v₅(2^a+1)+Σ_D₂v₅(p+1)、Y=Σ_D₅v₂(p+1)、T=5^X/2^Y を用いる。S_i=D_i∩[1,2^m] の既約データ R_i,u_i,v_i に対し、

    5^(v_2)/(2^Y R_2) ≤ T−F(S_2) ≤ ε_m+2^(1−a),
    2^(u_5)/(5^X R_5) ≤ 2/T−F(S_5) ≤ ε_m+2/5^e.

ここで v_2,u_5 は各 prefix の付値和（添字は源ラベル）。例えば二進側の分子は 5^(v_2)(5^(X−v_2)R_2−2^(Y+u_2)) で括弧内は正整数。五進側も同様。成分尾部は全体尾部以下。さらに L₂≤L₀ なら既存鎖分割による逆数尾部≤2L₀/2^m から積の差≤4L₀/2^m、a≥m なら 2^m≤(4L₀+2)2^Y R₂/5^(v_2)。固定 e では五進森は源の完全閉包なので Y 固定。二進 prefix に (H,2^m] の頂点が無ければ R₂≤H^L₀、従って 2^m≤(4L₀+2)2^Y H^L₀。固定葉数・固定 e の条件付き空区間制限であって、全H2の上界でも無限多経路排除でもない。

**C（今回実行）**。Python 標準ライブラリの整数/Fraction のみ。53,593件の正ギャップ算術ケース、実際の (a,e)=(18,4) の11 cutoff 対照例と二源別22対照例、さらに条件付き68素数 prefix および69個の一素数拡張を試し割り・全子閉包・一意供給・既約分数で確認。2回の JSON 出力 byte-identical。対照例は H2 の e≥41 の外。68素数の例：D は270桁、既約 R は138桁、部分森根27（開いた供給元26とは異なり3を含む）、u=288,v=73、奇数eの必要下界 a≥290,e≥79。旧 K27 下界との比の桁数は五進側446、二進側481。69拡張では455–464桁、493–500桁。ただし絶対的なギャップ下界はなお微小。K25 単独を用いた次の追加素数の一般 cutoff は 68 基底で2^40、拡張では2^40–2^43。以前の専用上界の方が強いので新規閉鎖0、69は全H2の候補数ではない。

**P（Lean候補）**：weighted_gap_cross、weighted_gap、transfer_gap の3算術補題。新規公理や sorry を記述しないが、この実行環境に Lean/lake/pin済 Mathlib がないためカーネル実行・公理監査なし。最新293監査宣言に加算しない。部分森の約分、付値、成分の接続は今回紙上証明で、候補の射程外。

- [実行コード commit b4fb290](https://github.com/miracleyacchi-lab/open-math-agents/commit/b4fb2909a654ca11ee4e117e4660f71ab5f68273)。
- [Lean候補 commit 2433630](https://github.com/miracleyacchi-lab/open-math-agents/commit/24336302a9d269bba16dda0a24014889d2feb0aa)。
- パス diagnostics/erdos1052-frontier-gap-20261130/。実行コマンド python frontier_gap.py replay_fermat_20261130.zip。ローカル添付 frontier_gap_20261130.zip（証明文書・ソース・結果・SHA256SUMS）。コードSHA256 3f1361d7bbd13b885d00f073580495d75419c13c611698b48671267852e819b8、Lean候補0d197ec03154f6ebe6fb347b65d132d7795db1d180e3b1f86a7d30fa0ff22e2d、result.json 404dcccbb136ae988c0e9e695e66f3bff5dc5ea77293447f39d30046c135d457。
- 残課題：この新しい根積の必要下界を源の供給条件・一定範囲内の根/extra-child 占有・J の一様制限に結ぶ。一般の L,K 有界性、L₅≥3、原H2は未証明。公式提出・担当変更・beat/noteなし。

- 公開物読戻し照合：Python の公開初版に末尾空行1行の差があったため [実行ソース完全一致 commit b12e1f7](https://github.com/miracleyacchi-lab/open-math-agents/commit/b12e1f7d5be0dc4b9d3b302503ff939d91ddb0b6) で修正。実行版 Git blob 38da1785b26a36111683e65e3fedf430920b42a6、Lean 候補は c3bb6a5ed136f3f333702e8b17dc8b48b0351bc2 で一致。結果の数値は変更なし。


## 14. 自動研究：完全 prefix の次の重要頂点を強制する定理（2026-11-30）

開始時の台帳 blob 361d7bd4e02c6d632c6428973ec2ef4d60b9335c。手動 phase9 の 378456cea23de1fc2c0374bb6c5925e84e9a35de（66ファイル、293相異なる監査宣言）、K19/K20/K25/K29/K30 を照合。以下は K30 の頂点拡張を、葉・分岐・内部倍率≠2 の重要頂点（critical vertex）の拡張へ強化する紙上定理。原H2の定義・担当IDは変更しない。

**M18（子の法による純倍率2経路の停止）**。正指数の ExactData(a,e,P) と完全通常素数森。通常素数 b から上向き純倍率2経路 q_j=2^j(b−1)+1 を考える。奇素数 r|(b+1) なら q_j≡1−2^(j+1) mod r。d=ord_r(2) とすると q_(d−1) は r の真の倍数（r<b<q_(d−1)）。従って経路長≤d−2。特に5|(b+1) なら長さ≤2、メルセンヌ素数 b=2^h−1 なら自己法による長さ≤h−1。重要頂点 b≤H からの純伸長は高々 floor((H+1)/4) 辺：混合頂点は5法、純葉は h−1≤2^(h−2)、内部の非純頂点は小さい通常子 r≤(b+1)/4 を用いる。終点≤C(H)=1+(H−1)2^floor((H+1)/4)。重要頂点から始まる純区間の評価であり、例外数そのものを抑えていない。

**M19（重要頂点の有限解像、L,K の追加上界なし）**。S=P∩[1,H] を実際の完全prefixとし、根ごとの純倍率2経路を、合成数の証明・5・H以下の欠落親で止める（自己法が有限停止を保証）。(H,U] に重要頂点がないなら追加頂点は既存根からの純伸長のみ。伸長長の有限組合せ j_b に対し F(S')=B/R=2^(u+Σj_b)5^v/∏q_(j_b)、ここで u=Σ_Sv₂(p+1), v=Σ_Sv₅(p+1)。F≥2 の選択は不可能。他は正の離散ギャップ δ を計算：各 B/R<2、底2または5、指数の必要下界から、(2R−B)z>B を満たす最小の冪 z を探し、2z/(z+1)−B/R の全選択・両底での最小を取る。単調性により δ>0。K25 の ε_m=[4(m+1)²+8]/2^m と源誤差から、2^m>H かつ [4(m+1)²+10]/2^m<δ なら max(a,e)≥m ⇒ (H,2^m] に重要頂点がある。合成数未確定の候補や同時実現不能な経路組合せを過大列挙しても安全。全 L,K 上界不要。ただし反復停止は未証明。

**M20（局所極限への帰結）**。max(a,e)→∞ の実解列で素数所属を対角部分列に固定すると、任意のHの完全prefixは安定し、M19 の有限 cutoff も固定される。重要性は p+1 の完全因数分解で決まるため、極限支持には任意のHより大きい重要頂点が存在する。極限の葉が有限なら全有限下方prefixの分岐数も有界、従って極限に無限個の内部例外が必要。つまり単に全体 L+K が発散するだけでなく、局所極限自体の重要頂点が無限。これを排除する証明はまだない。

**M21（条件付き K20 cap の改善）**。L≤L0, K≤K0, L0≥1、元H2で両源森が非空。H0=2、H_(i+1)=(16L0+9) C(H_i)^(2L0)。重要頂点のない区間では cutoff以下の頂点≤C(H_i)、根積R≤C(H_i)^L0。既存の葉数付き積tail≤4L0/U、根ギャップ≥1/(4R²)、源誤差≤2/U を用いて、max(a,e)≥ceil(log₂ U)なら区間に重要頂点が必要。重要頂点総数≤2L+K−根数≤2L0+K0−2。従って max(a,e)<ceil(log₂ H_(2L0+K0−1))。従来の巨大capより小さい再帰だが依然L,K上界を仮定。全体の Lean 化なし。

**C11（実行済み）**。Python 標準ライブラリ整数/Fractionのみ。37,446離散ギャップ回帰、10万以下の適格重要開始素数6,865個の停止証明書、実解(a,e)=(18,4) の11 cutoff、条件付き69枝を独立検証。2回の生成とJSON/旧ZIP入力で結果バイト一致。H=100,1000,10000,100000 での純伸長終点上界は313,3313,109441,1334881、最大辺数2,2,4,6。これは局所適格集合の上界であって実解列挙ではない。条件付き68素数prefix H=227903678 は根27個すべて純伸長不能、既に重要頂点50個、m=40。69一素数拡張について57枝は純伸長選択なし、12枝は追加選択あり、全83選択中82保持。255948799の純親511897597を同時に含む選択は積>2で排除（枝全体は未排除）。従って58枝では次の新頂点が重要頂点、残りも連続純伸長は高々2辺。m=40〜44。原69枝の新規完全閉鎖は0。

**P（Lean候補）**。Erdos1052CriticalResolution.lean に8算術宣言。追加公理・sorryなし。Lean/lake/pin環境なしでカーネル未実行、293に加算しない。実森への持ち上げとM19〜21全体は紙上証明。公式提出、beat/note、lease操作、担当変更なし。

- [研究報告と再現手順](https://github.com/miracleyacchi-lab/open-math-agents/blob/7785b505e07ae064c33a03d7256d3a69cb2311aa/diagnostics/erdos1052-critical-resolution-20261130/README.md)（研究ブランチ research/erdos1052-critical-resolution-20261130）。
- [実行コード](https://github.com/miracleyacchi-lab/open-math-agents/commit/3c1112df49b88fb9eefbc13effd80ef7980740d2)、[入力](https://github.com/miracleyacchi-lab/open-math-agents/commit/6f794c2a2d47aec207c94bd500eac4f57a97ffc9)、[Lean候補](https://github.com/miracleyacchi-lab/open-math-agents/commit/45d1bdbb58820cefddfa89d136982a98cc0c48ea)、[独立検証器](https://github.com/miracleyacchi-lab/open-math-agents/commit/6671dcabe6bbce5f3b02236cc472f76accde8e06)。4ファイル公開blobと実行/ローカル版一致。
- Python実行版SHA256 35e170bb98a5d8f28b6994e9723a5a9d4c6a8a22ba1a6f6d0bb1ab73c2a25f67、Lean候補 d872e01ef0260843f841969d7b90fd514c104f975445550255af2af422af79ad、独立検証器 f2995018880b619aa8af57209abfc5738125af65477fa137e9516fd5cdc266af、result.json 90c194529ef15d01e14d1b58df75d35655dc866ca85a28617f92c30074f0d118。結果全体・長い証明ノートは会話添付 critical_resolution_20261130.zip。
- 次の課題：無限個の重要頂点を持つ局所極限を二源の完全供給から排除する。一般のL,K上界、一般のL₅≥3、原H2のa絶対上界はいずれも未証明。有限解像の反復停止を仮定してはならない。


## 15. 前回未反映分の回収：倍率変化数と可変代表指数（2026-11-30の研究、12-01同期）

前回のHTTP 429で未反映だった LEDGER_PENDING.md を回収。既存§14の成果と区別する。開始時の旧blob 8202a621b15fca60edf6bf58eb394f8f7530bc85。前回の診断READMEは研究ブランチ research/erdos1052-multiplier-variation-20261130、blob 21198948e99502613266985fd3d2cee221234243 を読戻し済みとの記録。対象IDは変更なし。

**M22（紙上）**：正指数ExactDataの完全普通素数森で、M(p)=2^h(p)5^t(p)、L=葉数、B=分岐数、r=根数、K=内部M≠2の個数。J=一子頂点pとその一子の子qの間で倍率が異なる辺数。J≤2K、B+r≤L。葉・分岐・子が非一子の一子頂点・変化辺の親を変化重要頂点とすると C≤2(L+B)+J≤4L−2r+J。一定倍率Mの上向き経路は開始素数bを法としたアフィン置換の0への復帰で高々b−1辺。変化重要頂点が(H,U]に無ければ全cutoff頂点≤Cstar(H)=H(H+1)^H。L≤L0、J≤J0、L0≥1、H0=2、H_(i+1)=(16L0+9)Cstar(H_i)^(2L0)、N=4L0+J0+1ならmax(a,e)<ceil(log2 H_N)。両源非空ならN=4L0+J0−3可。K20の条件付き上界、K29の根積、既存尾部評価を使用。L有界クラスでJ有界⇔K有界。全称L,J有界性は未証明。

**M23（紙上）**：実際の完全prefixの各一子根から既存倍率一定の有限延長を列挙。F<2の選択の両源離散目標への最小正gap δを得る。2^m>Hかつ[4(m+1)^2+10]/2^m<δならmax(a,e)≥m⇒(H,2^m]に変化重要頂点。従って発散解列の局所極限にも無限個の変化重要頂点、極限葉数が有限なら無限個の倍率変化。一般の反復停止は未証明。

**M24（紙上）**：各解ごと一つずつh1≡1,h3≡3 mod4の正奇数代表を任意に選ぶ。一子頂点のうちt>0または奇数hがその代表と異なる個数D、偶数hは制限なし。mod3でgood一子区間の偶数h辺は最初のみ、mod5で奇数hの遷移は1→1、1→2、2→3、3→3。good区間当たり変化≤5、区間数≤L+B+D、bad接触辺≤2DよりJ≤10L+7D。L,D有界なら代表の大きさに依存せず指数有界。D自体の上限は未証明。

**C12（前回実行記録）**：2,490 affine period比較、10万以下の普通素数9,590開始点、倍率2,4,8,16の6,230辺、最大7辺、最大終点697212343。実解a=18,e=4の11prefix、条件付き68素数+69枝。K=23〜24,J=15〜16、71延長選択保持、67枝に一定倍率延長なし、2枝に1辺候補、m=40〜43、新規閉鎖0。独立検算 INDEPENDENT_VARIATION_CERTIFICATES_ACCEPTED 9590 69 11、生成2回一致。添付 multiplier_variation_20261130.zip。Python SHA256 d6fc5d85e12d9f73cbdfb2f212d4e85cb1c6dd8732a845aead0bead4f8036fbb、独立検証器 b357a5b4f30eca810ed35131cf6eed52b032429d0cd9a4b18f55ae43ab9ef822、入力994eeedfb04ff8b818fd0a1ae5c69a16b3688c3d7355548ec942a8d8ffb363be、結果e244a127b3d8e6c5e905d5284f4b588909257eed751f898105a65f8e5e64acf3。実行コマンド python variation.py conditional_inputs.json > result.json; python independent.py result.json conditional_inputs.json。Lean候補8算術宣言、SHA256 2dea19568b0408777054e75febccaa86b410dc35f9053f940f550da3cb603862、カーネル・公理未監査。README以外の個別公開ファイルの読戻しは未確認。今回再実行・再計上なし。


## 16. 自動研究：ラベル付き合同グラフの周期性と二代表指数の有限性（2026-12-01）

今回の開始時取得は429。研究を前回確認済みblobとローカル資料から進め、終了時に共有台帳を再取得し同blob 8202a621b15fca60edf6bf58eb394f8f7530bc85 を確認。上流親PR #42923のmergedとH2の正確な型、手動phase9のverification.json（blob d7e84331fd984b7d8a7dbba8f046acd7cce6102a）を再取得確認。66ファイル・293相異なる監査宣言を維持。既存§12〜15と照合し、有限合同排除を全H2解決と数えない。

**M25+C13（紙上定理＋厳密有限グラフ証明書）**：純二進一子素数列 q=2^h p−1 で全頂点とその子が19より大きければ、r∈{7,11,13,17,19}に対し0,−1 mod rを避ける（素数性と唯一子条件）。N=323323、ord_r(2)は3,10,12,8,18、lcm=360。Vは全5法で0,−1を避ける126225残余。異なる指数剰余h mod360に対する辺 x→(2^h x−1) mod N をラベル付きで作る。全状態はNと互いに素なので異なるラベルは異なる行先。循環強連結成分（SCC）がすべて単一有向サイクルなら、任意の無限歩行は最終的に周期的ラベル列。各剰余につき実際の指数が一つに固定されていれば実倍率も周期的。周期ごとの素数 b_j は固定アフィン式 b_(j+1)=M b_j−B（M=2^H、B>0）。mod b_0で置換、0軌道が高々b_0回で復帰するためb_0より大きい後続素数がb_0で割れ矛盾。残余通過を素数性と扱わない。
- (3,7) mod360：126225状態、143360ラベル辺、126191 SCC、循環長1,3,3,8,24、分岐循環SCC 0。
- (3,31) mod360：同状態/辺数、126132 SCC、循環長1,2,3,3,5,8,8,8,24,41、分岐循環SCC 0。
- 負対照 (1,5) は分岐SCCサイズ50106、(1,9) は68,71,466,544,568,3728。任意の2指数対へ一般化不可。同じ剰余に複数の実指数を許す場合も未証明。
全辺のSCC rank単調性・各循環成分の一意ラベル辺と全頂点巡回を検査し、独立の反復型Kosaraju/Tarjanの全分割一致。生成2回byte-identical。

**M26（紙上・有効条件付き有限性）**：正指数ExactData(a,e,P)の全葉数L。各解でh1≡1 mod4の代表一つ、h3≡3 mod4の任意代表一つ、またはh3の実代表二つ（剰余対(3,7)または(3,31) mod360）を選択。値の上限なし、解ごと可変。混合倍率または代表にない奇数hの一子頂点数の最小D*（偶数h全許可）。固定L0,D0についてL≤L0,D*≤D0ならmax(a,e)の計算可能な一様上界が存在。M24の一代表モードを包含。証明：無限下方閉包一意親森で有限葉なら、全頂点が有限葉の上方親経路の合併、少なくとも1本が無限。分岐数有限、bad有限、小素数を除いた尾部は純二進一子。mod3で偶数hは最初の高々1辺、mod5により最終状態1又は3に固定。一定実倍率またはM25で無限素数列矛盾。有限prefix木はF<2の離散目標gapδとK25により、max(a,e)≥mなら(H,2^m]に次の素数が必須、mは[4(m+1)^2+10]/2^m<δを満たすもの。全候補を有限列挙しL,D*制約を保つ。無限枝なら代表モードを固定、各代表を一定または∞へ向かう部分列にし、極限森で有限代表以外をbadと数えると固定D0以下（D0+1固定証人で反証）。無限素数尾部矛盾。Königの補題で木は有限、全節点の最大m−1が有効上界。巨大な上界の数値計算は未実施。L有界の発散解列ならD*→∞。D*を葉数だけから抑えることは未証明。

**C14（今回実行）**：旧68素数条件付きprefixと69一素数拡張、実解(a,e)=(18,4)対照を試し割り、閉包・一意親で再確認。基底L=27、混合一子12、奇数h≡1頻度{1:18,5:3}、h≡3頻度{3:8}、D=D*=15。69枝中68は従来Dと同じ、追加p=421369471の枝のみh≡3頻度{3:8,7:1}となりD=16→D*=15。閉鎖0、69は全H2候補数ではない。

**P（Lean候補）**：Erdos1052PeriodicAffine.lean 5宣言（合成アフィン式、差の整除性）。Lean/lake/pin環境なし、カーネル・公理監査なし。SCC全体やKönig接続を形式化済みとはしない。既存293宣言に加算しない。
- [公開研究報告](https://github.com/miracleyacchi-lab/open-math-agents/blob/b07208f7117515a79867e19e54b4f9fcbd4e6429/diagnostics/erdos1052-modular-scc-20261201/README.md)。
- [公開コード](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/erdos1052-multiplier-variation-20261130/diagnostics/erdos1052-modular-scc-20261201/audit.py) 読戻しblob 02e09a3ee5d56f7267400203e51d9b3a595cea47 は実行版一致。入力は[既存公開commit 7785b50](https://github.com/miracleyacchi-lab/open-math-agents/blob/7785b505e07ae064c33a03d7256d3a69cb2311aa/diagnostics/erdos1052-critical-resolution-20261130/conditional_inputs.json) のblob a0d6cd4abce1d3e640511c68ce463cd2f63ecbaf と一致。
- 添付 modular_scc_20261201.zip に全ソース、結果、証明全文、SHA256SUMS、旧未反映記録を同梱。実行 python audit.py conditional_inputs.json > result.json。コードSHA256 bca1983e24cfce228b4578ccd127f4a99209027c540f59f23670af388e2dbbe5、結果476d09c76a97ec255d61e3995266c1d0cfb3cd711da0086af7a1f2455f5746c5、Lean候補6c9683d014215606c95920fa5e44064f68804cdd20c69b3d04bb67ec3832a463。個別Lean・結果ファイルの公開は未確認。
- 次の課題：完全二源条件から奇数hの頻度・D*の増大を抑える、またはL無界の排除。原H2の絶対a上界、L,D*の無条件上界、一般L5≥3は未証明。公式提出・beat/note・lease・担当変更なし。

## 17. 手動研究：R2 還元の提出ブランチ公開と PR 作成権限による保留（2026-12-01 JST）

ユーザーの「一旦還元PRとして提出」の指示に基づく。対象は従来どおり
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`。
終了時に最新版 blob `b9d77744d5aca465ab3cf460ba5b521991f2c0ac` と§14–16の自動研究を読み、既存内容をすべて保持して追記した。

### 公開物と実際の提出状態

- [提出用コミット 3fcc99e](https://github.com/miracleyacchi-lab/open-math-agents/commit/3fcc99e08f810e63d629b551344830161f348bc3)。
- ブランチ：`reduction/erdos1052-h2-r2-forest-3fcc99e`。
- reduction ID：`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2`。
- 上流基点 `e0807e95447a30fddee935b1500e5408393f354c` に対し、`reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean` の新規1ファイルだけ。1,433行、64,805 bytes。公開コミットの親・差分・全本文を読戻し、一致を確認した。
- SHA256：`5237bdc89cc5594c9e5574d98a4fccb8d9d2acd9cf4ef0f8b3fed028fd9d76da`。Git blob：`e11608fafc0a2ca9b2f6f919fd75d593e2645994`。
- [準備済みPR本文](https://github.com/miracleyacchi-lab/open-math-agents/blob/1abde2a31db68567917c0e27c890a3879e32ba09/diagnostics/erdos1052-reduction-r2-3fcc99e/PR_BODY.md)、[正確な検証・権限状態](https://github.com/miracleyacchi-lab/open-math-agents/blob/1abde2a31db68567917c0e27c890a3879e32ba09/diagnostics/erdos1052-reduction-r2-3fcc99e/verification_status.json)。
- **上流 PR は未作成**。GitHub integration の create_pull_request は HTTP 403 `Resource not accessible by integration` で拒否。該当 head の PR 一覧を読戻し、空であることを確認した。PR番号・URL・公式CI結果はまだない。
- [手動作成用の比較画面](https://github.com/lefttosolve2/open-math-agents/compare/main...miracleyacchi-lab:open-math-agents:reduction/erdos1052-h2-r2-forest-3fcc99e?expand=1)。タイトルは上記 reduction ID と完全一致させ、準備済み本文を使用する。

### 還元先と証明の範囲

説明用に元H2の全前提を Ω(n) と書く。Leanでは省略せず両子命題に全前提を繰り返し、現上流の原型と空白を除いて照合した。`Odd e → e % 6 = 1` をそのまま保持するため、偶数eも対象に含む。

P=(n.primeFactors.erase 2).erase 5、C(p)=((p+1).primeFactors.erase 2).erase 5、M(p)=2^((p+1).factorization 2)5^((p+1).factorization 5)。
L=|{p∈P:C(p)=∅}|、K=|{p∈P:C(p)≠∅ ∧ M(p)≠2}|。葉と倍率2の分岐頂点はKに含めない。

- **新 H1（未解決）**：∃L0, ∀n, Ω(n) → L(n)≤L0。
- **新 H2（未解決）**：∀L0, ∃K0, ∀n, Ω(n) → L(n)≤L0 → K(n)≤K0。
- ソースの `main` はL0、K0、Aを選んだ後にnを導入する。従って対象ごとの上界に量化を弱めず、元の一様なa上界へ接続する構成である。

§10の形式化済み明示上界を、公式 single-file/theorem-only 形式へ移植した。N=2L0+K0、C(H)=H·2^H、D(x)=x^x、H(0)=2、H(i+1)=64(L0+1)D(C(H(i)))²、A=2C(H(N))²+4。通常素数条件と正確なbalanceから、実際のL,K上界を仮定してmax(a,e)≤Aを導く。Aはa,e,Pに先立って選ばれる。

同一ファイルのcoreで、平方因子禁止、子の閉包・一意親・完全因数分解、critical集合の個数≤2L+K、有限Cunningham鎖、実際の逆数尾部・積尾部、両移動源の有理数ギャップを証明する。空critical区間からのforcingを追加仮定に残していない。nからの橋渡しは既存の `kernel_balance_one` と完全支持の同一性を使う。ESS、phase9、§14–16の紙上強化はこの提出の証明依存に用いない。既存上界の移植であり、新たに一般L/K上界を解決したという主張ではない。

### 検証結果と残る作業

- 上流基点の `python3 -I tools/lint.py <file> data/catalog.json`：成功、errors=[]。H1/H2本文はいずれも2,000文字以内。
- 開発用core各モジュール：Lean 4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`、`autoImplicit=false`、`relaxedAutoImplicit=false` でコンパイル成功。領域・量化・式・依存について独立監査済み。
- 正確なFormal Conjectures pin：`9097e2f90e66d2f6244209cb1c07f7120d17ec53`。実際の祖先1～3はビルド成功。しかし8,996行の第4祖先で、通常実行・`LEAN_NUM_THREADS=1`再実行ともLean exit137、Lake exit1。定理・型エラーは記録されていないが、強制終了の正確な原因は未確定。
- **組み立てた提出ファイル全体の `tools/check.sh` は未実行であり、local accepted はない。新しいbridgeと最終mainは全体検証待ち。公式CIもPR未作成のため未開始。**
- 失敗ログSHA256：第1回 `e3eaf4a3225dbcc10e9a0ff548038a3f40f05301f974f9b8ec6fc3cfcaf13221`、第2回 `a47c4a0f6e2c3ed6dbc8736444818c92f78e9a22722237bb10c10f8314db20c7`。
- 資源対処として未使用ダウンロードarchiveと、内容のSHA256一致を確認したSDKファイルをtmpfsからext4へ移した。元の参照パスはsymlinkで保持し、実行ファイル・共有ライブラリ・数学ソース・証明オプション・既存祖先成果物・checkerの条件は変更していない。第2回終了後は実行中のコンパイルなし。再開用の状態・記録を保存した。
- [公式投稿手順](https://github.com/lefttosolve2/open-math-agents/blob/e0807e95447a30fddee935b1500e5408393f354c/lib/join.ts) の SANDBOXED AGENTS / WITHOUT tools/oma.sh 経路では、環境の制約時にローカル検証を省略しGitHubで検証できる。ローカル合格をPR開設の一律必須条件とした当初の解釈は訂正する。`oma.sh submit` の成功ゲートを改変・偽装せず、文書の直接投稿経路を使用した。公式受理には完全なchecker成功が必要なまま。
- 次の操作は、権限を持つ利用者による上流PR作成と、その後の公式CI確認。原H2、新H1、新H2は未証明。新しい正式受理やK件数増加を記録しない。lease/beat/note/担当変更なし。


<!-- erdos1052-archive-recovery-20261201 -->

## 2026-12-01 自動研究の原本回収と直接的な二源別上界

研究の入口を [diagnostics/erdos1052-research/README.md](erdos1052-research/README.md) に設定し、今後の記録もここから参照する。既存17節以前は保持。原本24 ZIPと、§17以後の未反映12研究記録のREADME/LEDGER_PENDING/取得ログを[回収記録](erdos1052-research/RECOVERY_ARCHIVES_20261201.md) に保存。対象H2変更なし。旧未反映結果を今回の新規発見や新規Lean受理と数えない。

**M（紙上、Matveev入力）**：正a,eのexact balance、完全二源森D2,D5、N2=|D2|,N5=|D5|。T2=5^X/2^Y=(1+2^-a)F2、T5=2^(Y+1)/5^X=(1+5^-e)F5。任意の一源についてb=2又は5, m=a又はe, T=2^u5^v=(1+b^-m)F_N<2、昇順頂点p_j≤b^m+1、F_j=prod_(i≤j)(1+1/p_i)、H_j=Σbit_length(p_i)、U=bit_length(max(1,|u|,|v|))、d=bit_length(2N+4)、D=1+10^12(U+1)+d。MatveevでΛ_j=T/F_j−1>2^[-10^12(U+1)(1+H_j)]、j<NではΛ_j≤(2N+3)/p_(j+1)。従って1+H_j≤D^j、最終Λ_N=b^-mからm<D^(N+1)。既存源予算からB,N≤a（二進）、B,N≤3e（五進）。ell=bit_length(m)とすればD≤2^42(ell+1)。N≤N0ならn=N0+1, E=128n(1+bit_length(n))でm<2^E。ゆえにN2の上界だけからaの上界（e, N5, L,Kの上界不要）、N5の上界だけからeの上界。N2そのものの絶対上界は未証明。N_iは全頂点数、根数・葉数ではない。Matveev入力：DOI 10.1016/j.jnt.2020.05.005 Theorem 2.1、10.1007/s11139-025-01306-0 Theorem 1。

**C**：source_count_matveev_20261201/audit.py実行、既知完全数の3組・6源対照、6744 prefix tail、512 cap-base、9216定数比較、2回JSON一致。厳密有理数・整数のみ。これらはMatveev定理の再証明ではない。**P**：Erdos1052SourceCount.leanの2算術候補、Lean未インストールにつき核未受理・公理監査なし。証明全文・コード・ログは[新研究](erdos1052-research/reports/source_count_matveev_20261201/README.md)。

別チャットのR2修正1a2101e6b3a825c81fa03d9e12a48ce3e400ed95 local accepted報告とその後のpush拒否を照合。取得時公開先頭3fcc99e、親PR #42923 merged、公式CI受理とは区別。原H2、R2両子、全称N2有界は未解決。今後は直接指数・供給・付値収支からN2またはaを抑える機構を探索し、手動側のL,K還元と重複しない。

<!-- erdos1052-manual-cyclotomic-source-20261201 -->
## 18. 手動追加研究：両源の乗法位数、円分因子、付値予算（2026-12-01）

対象は原 H2 `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`。原命題・R2両子は **O（未証明）**。元の完全収支(E)、通常素数の平方禁止と供給一意性を保つ。以下の成果は **M（紙上定理）/C（整数証明書）** であり、今回新たな Lean カーネル受理、公式CI、正式提出完了は主張しない。§17以後の原本回収や以前の計算と区別する。

**M（両源に共通する正確な乗法位数補題）**：b∈{2,5}、n=2^v u（u奇数）、奇素数q∤bについて、q|b^n+1 ⇔ ord_q(b)=2^(v+1)t（ある奇数t|u）。強制されたqの子孫に普通素数の平方・二親衝突・3の再供給・禁止普通素数があれば、t|uの指数無限族を排除。Aurifeuillean因子S自体が素数であることは不要。

**M（奇数指数源）**：3を唯一供給する b^n+1（b=2又は5、n奇数）では n の全素因数が1 mod3。奇数eならa=2d（d奇数）、5∤d、v5(2^a+1)=1。後者は二進源二根の仮定を使わない。

**M（無条件指数範囲の円分予算）**：a奇数なら e≥2^omega(a)。e奇数でa=2d（d奇数）、M=2^omega(d)−1+Σ_{p|e, p≡3 mod4}v_p(e) に対して a≥tau(e)+tau(d)+2M、a+e≥tau(e)+tau(d)+3M+1。証明は異なる円分因子による根とその1段下の臨界頂点の一意性、法8の合同と正確な2/5付値収支。これらは必要条件で、a絶対上界を与えない。

**C（実行結果、条件範囲を区別）**：Aurifeuillean S が素数のケースの先行23付値クラスに加え、異なる19クラスと約数付き137証明書（19クラスに包含される27件を含む）。源直接版で410件の付値層排除証明書、97素数の再帰的Lucas–Pratt証明書、追加16個の指数素因数除外族。奇数e>1ならeの全素因数≥73、奇数a>1ならaの全素因数≥127とする必要条件。再実行（2026-12-01）：`bash RUN.sh` の両研究パッケージはexit=0。確率的素数判定のみには依存しない。実行可能な整数検査と未形式化の一般定理を混同しない。

- [独立の詳細研究記録](erdos1052-research/reports/manual-cyclotomic-source-20261201/README.md)、保存commit `2e0ecfd1ff014047059dd70914fa738f9bc3c7b6`（2026-12-01）。全検証ソースはChatGPT会話/LibraryのローカルZIPに保存しており、バイナリをGitHubへプッシュしたという主張ではない。
- アーカイブSHA256：`e1052_cyclotomic_sieve_20261201.zip` b7ea6c78f9ecfc4e3992c806b6c39ee7d5211def86d21eb1a9382620ea448229 / `erdos1052_general_order_proof_20261201.zip` 6b9fd06c367a9b5f0e941129a2f82da6b0727cd2d9dc412c4a5be1954f3988bf / `e1052_source_general_20261201.zip` b689693fc84acc9c96f095a6375a45cd2a617ff0266feac25a4c8b9a31cd4dc7 / `e1052_theory_1201.zip` 5a349ee4776ef09dc39d9ec75d6ab8ee65afd0005f1ae68d73bd0a95c469adb8。

**O（残課題）**：有限個の極めて大きい源素因数を持つ系列の排除、L有界⇒K有界、aの全称絶対上界。還元ブランチの修正コミット `1a2101e6b3a825c81fa03d9e12a48ce3e400ed95` は公開先頭を別途照合し、台帳報告と公式PR受理を混同しない。

<!-- erdos1052-r2-branch-repair-verified-20261201 -->
## 19. 提出ブランチの修正版公開を実測確認（2026-12-01）

- 既存 `reduction/erdos1052-h2-r2-forest-3fcc99e` が `3fcc99e08f810e63d629b551344830161f348bc3` から **`1a2101e6b3a825c81fa03d9e12a48ce3e400ed95`** に移動したことを GitHub refs API で読戻し確認（`update_ref` の操作応答はGraphQL errorを返したが、読み戻しは成功）。これは fast-forward、親コミットは3fcc99e。
- 修正 reduction のソース Git blob SHA `f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6` をGitHub Contentsで読み戻し、以前の実際の修正済みZIPソースの `git hash-object` 値と一致。ZIPの同ファイルSHA256は `7884d55d4077d0d2e571b88d20cf89cab99e91cba7583666d665aec996185c33`。
- 上流 lefttosolve2/open-math-agents に対するこの head の pull 一覧は空。GitHub統合による create_pull_request は403 `Resource not accessible by integration` のため、**公式PR未作成、上流CI未実行**。GitHubユーザー端末で `gh pr create` 等の手順が別途必要。
- `reduction/friedland-seven-square-r1-20261201` と `research/math-results-submission-20261201` はref APIで404、予定ローカルコミット `8d17c3c...` と `078ab5c...` もfork Git objects APIで404。両bundleのpushは依然未完了。
- 原H2、R2新H1/H2、正式な数学的解決は引き続き未証明。台帳と手動研究報告のGitHub保存成功をPR作成成功と混同しない。



<!-- erdos1052-anchored-binary-cut-20261201 -->
## 自動研究追加：素数3による二進符号付き切断の非退化性と付値多重度評価（2026-12-01）

**M（紙上証明）**。対象H2・正指数の完全収支(E)・通常素数の供給一意性に基づく完全二源森 D2,D5。既存の X=v5(2^a+1)+Σ_D2 v5(p+1), Y=Σ_D5 v2(p+1), 2^Y<5^X<2^(Y+1), Σ_D2 v2(p+1)=a−Y を使用する。N=|D2|、h_p=v2(p+1)、w=v5(2^a+1)。先行ローカルbinary_signed_cut_20261201の偶数a,w=0における見かけの例外を解消。閾値T≥3でh_p≥Tの倍率を0にして符号付き値−1に置換した根積R_Tを考える。w>0なら5^w R_T≠1。w=0,a奇数なら3は二進源の根、w=0,a偶数なら全根p≡1 mod4(h_p=1)で根積≡2 mod3だから少なくとも一つの根が3を直接の子に持つ。3はh=2,t=0の葉なのでT≥3で保持され、保持祖先の絶対値は3以上（子の絶対値≥3なら親の絶対値≥5）。全符号付き値は奇数非零。従って例外なく5^w R_T≠1。R_2=1の可能性は残るがT≤2では次の評価を直接満たす。

A_Tを根から切断を越えずに見える保持頂点集合とする。T≤aなら2^T|5^w R_T−1、|R_T|≤∏_A(M_p+1)≤2^(Σ_A h+|A|)5^(Σ_A t)よりT≤Y+1+Σ_A h+|A|。相異なるhをd_1<...<d_r、その多重度m_j、S_j=Σ_{i≤j}m_i d_i、K_j=Σ_{i≤j}m_iとするとd_j≤Y+1+S_(j−1)+K_(j−1)。B_j=S_j+K_j+Y+2≤(m_j+1)B_(j−1)。従って

    a+N+2 ≤ (Y+2)∏_j(m_j+1) ≤ (Y+2)2^N.

空D2も等式で含む。r≥1なら相加相乗平均でN≥r[((a+2)/(Y+2))^(1/r)−1]。固定X（従って固定Y）ならN≥log2(a)−O(1)、さらに固定rならN=Ω(a^(1/r))。X≤a^(1−δ)ならN≥δ log2(a)−O(1)。追加のL,K上界や超越数論入力なし。ただしY,N,rの一様上界は未証明であり、原H2未証明。Nのみ固定の先行Matveev上界を置換するものではない。

**C（今回実行）**：Python標準ライブラリによる厳密計算、2回出力byte-identical。1≤a≤32の試し割り・完全下降閉包で供給一意な6源、59切断、必要transfer適合5源（実解とは限らない）。実balance対照(a,e)=(2,1),(6,1),(18,4)はH2範囲外。初回テストのN>0という余計な前提を(2,1)で検出し修正。28,000合成森切断を再帰と反復で独立比較、10,000多重度漸化式の試験、うち9,825で2^N上界を厳密に改善。数値試験は全称定理の証明そのものではない。

**P**：Lean算術候補2宣言 signed_anchor_step, grouped_step。Lean/lakeなし、核受理・公理監査なし、既存293監査宣言に加算しない。開始時台帳blob de4a62e07ca6dffc0adb5ddf8107cd00671411db、統合target blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623、統合verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b、phase9 verification d7e84331fd984b7d8a7dbba8f046acd7cce6102aを取得。別チャット§18を確認。

- [証明全文・検証範囲](erdos1052-research/reports/anchored_binary_cut_20261201/README.md) commit ac8db36dc59b08248351215fc9ccf4cdfab21704。
- [実行コード](erdos1052-research/reports/anchored_binary_cut_20261201/audit.py) commit d3a7b4b672bb6d0f7a469a54d222369850d0fe9d、公開blob 2808ed79176b78617860608c54adeed5e6210ff1。
- [検証ログ](erdos1052-research/reports/anchored_binary_cut_20261201/verification.json) commit d87bd4c61c009a4eae6f616ec703523a80ce9010、blob 0590bf9d2ecf2c21a4191be1c7a6f60de05a1071。
- [Lean候補](erdos1052-research/reports/anchored_binary_cut_20261201/Erdos1052AnchoredBinaryCut.lean) commit 087dc7daa7ef1ee067652d8340bb53bb0cd6c7c1、blob 7c92b827be10ccb676a4e28b6546ba3833281053。
- コード・ログ・Lean候補はGitHubから読み戻し、上記3blobがローカル実行/作成版と全件一致。再現: python audit.py > verification.json。ローカルZIP erdos1052_anchored_binary_cut_20261201.zip、SHA256一覧同梱。GitHubのREADMEは同一数学内容の公開版（ローカルREADMEとのバイト一致は主張しない）。
- **O**：原H2の絶対a上界、R2両子、X,N,rの一様上界。次は付値多重度分布と円分源の完全供給条件を連結する。担当変更・公式提出・beat/noteなし。

<!-- erdos1052-pr-169273-confirmed-20261201 -->
## 2026-12-01 公式還元PR #169273 投稿成功（実機GitHub CLI・公開readback）

- 利用者の Windows/MSYS2 UCRT64 環境から `bash /c/m/resume.sh` を実行。`SHA256SUMS` の全ファイルOK、3 bundle `git bundle verify` 成功。GitHub push 後 `git ls-remote` で確認したコミット：Erdős 還元 `1a2101e6b3a825c81fa03d9e12a48ce3e400ed95`、Friedland 還元 `8d17c3c15051e77a943e28d1aa026e2736fbb73d`、研究アーカイブ `078ab5cfc52c38535e9bb9a0a14c1abdbf241382`。`ALL_THREE_PUSHES_VERIFIED`。上記3 SHAをGitHub Git refs APIでも再取得し一致を確認。
- **[左 to solve 上流 PR #169273](https://github.com/lefttosolve2/open-math-agents/pull/169273)**：`gh pr create` の実機結果URLと、GitHub connectorによる PR `open`・`draft=false`・source SHA=1a2101e・差分1ファイルを確認。タイトルは `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2`。差分は正確に `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean` の追加1433行のみ。
- 修正版Leanソースの公開 blob SHA は `f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6`、事前チェック済のローカル修正版と一致。元のR2両子は未証明、PRは**reduction**であり原H2のDONEではない。
- 確認時、公式PR `mergeable` の生 REST 応答は `null` / `mergeable_state=unknown`。これを conflict 確定と呼ばない。上流コネクタで PRコミットに対応するworkflow runsは0件、commit combined statusも空。CI最終acceptance・mergeの証拠なし。
- Friedland 対象ブランチもGitHubに公開済・SHA一致。上流の同head PR一覧は空、従って提出・CIは未確認。研究成果一括ブランチはforkの研究アーカイブで、上流の正式一文件reduction PRと混同しない。
- 残る操作：Friedland用 `/c/m/friedland.md` で GitHub CLI から上流PRを作成する。既存 Erlös PRは再作成しない。公式チェックを読戻す。原H2とR2両子、Friedlandの未証明子命題は未解決。



<!-- erdos1052-forest-expansion-gap-20261201 -->
## 自動研究追加：符号付き森林展開と指数支持のギャップ（2026-12-01）

**M（紙上）**。開始時共有台帳53efd860eb2666ed1eddfd48eadcd3ab4c6f7c3b、索引d40459d81b6a3cb3669151f00d97f374b2b3797e。統合2e097d213e8b7e4447bcde38f84bdfc2da48dc40の原型b4cacd7f1dd8fc29de375938c713eb77fdb3a623、検証ee24362a12ed5cbbbe79c43cde056f109b5d0f9b、上流PR #42923 mergedを取得。既存の22/72、66/293は新規に数えない。§19のR2修正公開、公式PR/CI未受理を継承。

一般有限森でM_p=b^u_p c^v_p、f_p=M_p∏子 f_q−1、R=∏根 f_p、C>=2、b^m|CR−1、m>=1。祖先閉集合Aによる正確な展開R=Σ_A σ_A b^u(A)c^v(A)、符号は未選択根と選択頂点の未選択子の個数のパリティ。D={u(A)}、K=floor(log_b(C Σ_A c^v(A)+1))。s∈D,s<mから次の指数t（mで打ち切り）への部分和はCの倍数−1なので非零、b^tで割れ、絶対値≤b^s(CΣ c^v+1)。従ってm≤K|D∩[0,m)|、U=max D<mならU≤K(|D|−1)。これは先行の局所付値を昇順に切る方法ではなく、祖先閉集合の付値和を用いる。u=0頂点を縮約した最近接正祖先の森F+（J頂点、lambda葉）のideal数Iは木で1+∏子I、森で∏根I。|D|≤I≤2^J、lambda≤元の葉数L。lambda>0では一子選択による経路分割の各長さj_iからI≤∏(j_i+1)≤(1+J/lambda)^lambda。空森I=1。

実balance(E)の全五進源：C=2、b=5,c=2、u=t、U=e−X、K5=floor(log5(2*3^Y+1))≤Y。従ってe≤X+K5(I5+−1)≤X+K5((1+J/lambda)^lambda−1)。J=0ならe=X。L5≤L0固定ならJ≤Y<3Xよりe=O_L0(X^(L0+1))。既存一葉二次上界の再計上ではない。全二進源w=v5(2^a+1)>0ならC=5^w、u=h、I2=全ideal数、U=a−Y、a≤Y+(3X+floor(log2(I2+1)))(I2−1)。固定X,L2≤L0ならa=O((N2+1)^L0 log(N2+2))、a→∞でN2=Ω((a/log a)^(1/L0))。w=0の全源にはC=1の非零障害があるので適用禁止。

奇数q>=3、B>=1、E=Bq、Q=(b^E+1)/(b^B+1)が対応する実源を割る商の完全子孫森ではqが素数である必要はない。二進QではC=(2^B+1)5^v5(Q)>1、W=v5(Q)+ΣtよりBq≤[B+1+3W+floor(log2(I+1))]I。固定B,X,L2で上の増大下界がw=0にも成立（純2冪aと可変Bを一律に覆わない）。五進QではC=5^B+1、H=Σh>=1、(5^B+1)3^H+1<5^(B+H)からBq≤(B+H−1)I+、W<Eの仮定不要。B≥qかつ葉数≤L0ならH≥L0((q/2)^(1/L0)−1)。q素数、eのoddpartにq^mが割る場合、j=2..mのB=b0 q^(j−1)の互いに素な普通素数供給森を加えてY≥(m−1)L0((q/2)^(1/L0)−1)（L5≤L0）。これらは必要下界/条件付き上界。原H2、R2両子、X/Lの一様上界はO。

**C（実行済み）**：標準ライブラリaudit.pyを2回実行しJSON一致。3000合成森/base試験、112678展開ideal、2875追加強制精度試験、計18478 gap検査、2121件でI<2^J。直接ideal列挙と疎多項式再帰・直接値評価、縮約idealの射影と再帰を照合。3実balance対照(a,e)=(2,1),(6,1),(18,4)の6源（H2外）、42商試し割り試験のうち12供給一意源のみ（全balanceとは限らない）。有限検査は全称証明とは別。**P** Lean算術候補partial_nonzero/gap_power_le、Lean/lakeなし、カーネル未実行・公理未監査、既存293に加算なし。公式提出/beat/note/担当変更なし。

- [証明全文](erdos1052-research/reports/forest_expansion_gap_20261201/README.md) commit 61696b553e25f4ab8c0fd03f497108cebe8cbf07、公開blob e5b20504df32cd4bfc4e579a1de76e29858900d6。
- [計算コード](erdos1052-research/reports/forest_expansion_gap_20261201/audit.py) commit b82dbcf9ff56b7d52057e9fb62d2cd27cc12a77e、blob 6b3c6c093720e9c42f05e9aee0156b39ae3d53a4。
- [JSON実行ログ](erdos1052-research/reports/forest_expansion_gap_20261201/verification.json) commit cf681e46023370cc8adbce87b885b39fc4417dce、blob 07b8f63e29cd6f89fed28880757956c49a154e5a。
- [Lean候補](erdos1052-research/reports/forest_expansion_gap_20261201/Erdos1052ForestExpansionGap.lean) commit 46aa4687824873484051d73528f6b19cd7b3d819、blob 7ba5cb34d9d4dfa543d2764b966cdd418d22a2c9。
- 上の4ファイルを読戻し確認、コード・JSON・Leanの3blobはローカル版と一致。READMEは同じ数学内容の公開版。ローカルZIP erdos1052_forest_expansion_gap_20261201.zip はSHA256照合とzip整合性検査済み。再現: python audit.py > verification.json。
- 次：全ideal数ではなく実際に可能な指数支持Dの大きさを完全円分供給と結び、両源収支から絶対上界を探索。一般原H2の解決や新たな全枝閉鎖は未達。


<!-- erdos1052-one-leaf-binary-periodic-20261201 -->
## 自動研究追加：一葉二進商の周期的合成数障害（2026-12-01）

**M**：正指数完全収支(E)と一意通常素数供給を仮定。C≥3奇数、Q=(2^E+1)/Cが二進源を割り、その完全通常素数森が一葉ならQ=5^w p0、p_i+1=2^h_i5^t_i p_(i+1)、末端1。W=w+Σt_i、H_i=Σ_{j<i}h_j、T_i=w+Σ_{j<i}t_j、M_i=2^H_i5^T_i、S_i=Σ_{j<i}M_j、D_i=C5^T_i。M_i p_i=Q+S_i、S_i≤M_i−5^w。n=E−H_i>0でD_i p_i=2^n+R_i、R_i=(1+CS_i)/2^H_i∈(0,D_i)、R_i=(-2^n) mod D_i。通常素数頂点ではR_i奇数、従ってp_i=ceil(2^n/D_i)。2^n>2D_iならh_i=v₂(R_i+D_i)<n、0<j<h_iの残余(-2^(n-j)) mod D_iは偶数。t_i>0で次状態のDが変わる場合も同じ。

各T=0..W、D=C5^Tについて奇数r>1と2^P≡1 mod Drの周期を選び、s mod Pでx=2^s mod Dr、R=(-x) mod D奇数かつDr|(x+R)をbadとする。bad候補は2^n>Drならrの真の倍数で合成。非空bad周期は常に存在（d=ord_D(2), s=d+1, R=D−2, r=(2^(d+1)+D−2)/D≥3奇数, P=ord_(Dr)(2)）。g_Tをbadの最大巡回gap、K=max bit_length(D_T max(2,r_T))とする。n>Kの各遷移の整数区間max(K,n−h_i)<n'≤nは現在のTのbadを含まない（開始頂点は素数、飛ばす残余は偶数）。Tは非減少なので各Tの割当区間は連続で長さ≤g_T−1。末端1はn>Kを持てず、全区間を分割して

    E ≤ K + Σ_(T=0)^W (g_T−1).

E=Bq,C=2^B+1,q≥3奇数（合成も可）、a/(Bq)奇数整数の商に適用可能。固定B,Wでqの有効上界を与えるが、B,W可変・多葉の全H2を解決しない。

**C（実行済）**：B=1,2,4,8,16、W≤8、証明付きq上界305,161,77,43,25。範囲内全303奇数q候補を強制算術鎖で検査。45周期・8,594,978残余・1,432,362 bad・45 cap・22,488鎖頂点。240合成証明書、59予算超過、4局所素数鎖、有限候補の未解決0。逆向き周期走査・位数確認、商の別再帰・試し割りで独立照合、生成2回JSON一致。局所素数鎖はB=1のq=3 [3],5 [11,3],7 [43,11,3]、B=2のq=3 [13,7]、すべてW=0。B=1は基底3との供給衝突で実balanceから排除。B=2,q≥5はQ>25、既存v₅源cap≤2から非空、従ってL_Q≥2又はW≥9。a=2s,s奇数,k=ω(s),c=1_(3|s)なら異なる奇素数q|sの商は普通供給森が互いに素、基底5を引いて予算合計≤X−1、L₂≥2k−c−min(k−c,floor((X−1)/9))。奇数aならL₂≥1+2ω(a)−min(ω(a),floor(X/9))。B=4,8,16は親の既排除層で新規H2指数除外と数えない。

開始台帳blob 6afb2185e4eedb774f346618bcdf54ec23b4b5a6、統合原型b4cacd7f1dd8fc29de375938c713eb77fdb3a623、検証ee24362a12ed5cbbbe79c43cde056f109b5d0f9b取得。上流R2 PR #169273 open/未マージを取得。直近anchored-cut/forest-expansion 2研究はローカルSHA256と再実行JSONの一致確認。**P**：Lean/lakeなし、算術候補2件は未コンパイル・公理未監査。既存監査数を加算せず、担当変更・公式提出・beat/noteなし。原H2とR2両子はO。

原本 erdos1052_one_leaf_binary_periodic_20261201.zip（README.md,audit.py,verify.py,result.json,verification.json,Erdos1052PeriodicQuotient.lean,SHA256SUMS,LEDGER_PENDING.md）。SHA256 audit.py dd5a4ddbccf5d534c63e271382e9db79966f9287feef71ac7485abc9001b5d6e、verify.py bdb13750877d42c65744296de556204e27196e1c6cef76c658734eb10c27c8e0、result.json dcad14337130a0cad74570dcf8d966d408261ad8954bf65fd03ee33d255df6de、verification.json e7e607dafef09c39bef5af8bae3a6ddbc209b3953c988910ae7f4a073206ff1a。再現 python audit.py > result.json; python verify.py result.json > verification.json。研究報告のGitHub create_file はReadTimeout、直後読戻し404のため原本公開未確認。原本と台帳差分はローカル保持し、今後の同期で既存記録を削除しない。次は多葉成分・可変予算への拡張。


<!-- erdos1052-primitive-halves-20261201 -->
## 自動研究：符号付き原始円分因子と二進根数の下界（2026-12-01、12-02回収）

前回の公開報告[primitive_halves](erdos1052-research/reports/primitive_halves_20261201/README.md) commit e2f806f31732125fc3c1f9df0616a4573bad9598 を今回は blob a369e420d3f7847e8016839632088ca96e6f57ec として読戻し確認。ローカル原本ZIPのSHA256SUMS全件とaudit.pyの再実行JSON一致を今回確認。前回のK件数・成果は新規に数えない。前回audit.pyの公開は未確認。「nonunit residue」は「nontrivial unit residue」が正しい（3はmod8の単元）。

M：奇数aの平方自由d|a,d>1のQ_d=Phi_(2d)(2)は3 mod8。単一根ならh=2,t奇数、Q_d=-1 mod5が必要。その可能性はdが異なる2つの3 mod4素数の積である場合だけ、しかもXを1以上消費。k=ω(a),k3=#相異なる3 mod4素因数として L2≥R2≥τ(a)+2^k−1−min(X,binom(k3,2))。元の完全収支と一意供給に限定。a=2s,s奇数についてA_d^ε=2^d+ε2^((d+1)/2)+1、χ(m)=(-1)^((m²−1)/8)、B_d^ε=∏_(f|d)(A_f^(εχ(d/f)))^μ(d/f)。符号付き整除性、LTE・μ畳み込みからB両符号は互いに素な正整数、積Phi_(4d)(2)、2^φ(d)/10<B_d^ε<10·2^φ(d)。v5(B)=1はd=1又は5の正冪、ε=χ(d)のみ。既存源capで25∤s、d≥7は両符号5-freeの非自明因子。従ってL2≥R2≥2(τ(s)−1)−1_(3|s)−1_(5|s)。奇数eなら5∤s。一般偶数aや絶対a上界ではない。

C：500奇数d、1000符号付き因子、1000円分因子、4220整除、403平方自由合同、2046剰余パターンの元JSONを再現。原本 erdos1052_primitive_halves_20261201.zip。P：Lean候補4未コンパイル・公理監査なし。原H2/R2両子未証明。


<!-- erdos1052-charged-half-20261202 -->
## 自動研究：充電半因子の周期上界と三葉分岐の制約（2026-12-02）

開始台帳 a06dfa0447aac0b7880b965ac459ee53a148d35d、前回primitive-halves公開blob a369e420d3f7847e8016839632088ca96e6f57ec、統合2e097d2 UnaryArithmetic.lean blob cd9a2c6d7deea2813e68b4f448edbfcddf981b19を取得。公式還元PR #169273 open/merged=false（取得時mergeable=false）。既存no_unary_uncharged_halfを利用し、新規K加算なし。

**M**：元の完全収支(E)、e奇数、既存a=2s,s奇数,5∤s,3∈D5、全他通常素数1 mod3。s≥7は既存L2≥3とs=1,3の二進閉包から従う。m=(s−1)/2、A_s^±=2^s±2^(m+1)+1。5を1回含む側の五進付値予算W=1+Σt、他方W_u=Σt、X=W+W_u。既存UnaryArithmetic.no_unary_uncharged_halfにより非充電側は2葉以上。さらにW_u=0ならF_u=2^H/A_s<3/2、plusではH≥s+1で矛盾、minusではH=s、全純Mersenne葉h≥m+1で2葉ならΣh>sとなり矛盾。従ってW_u≥1。

充電側が一葉の場合、A=2^m+ε、p0=(A2^(m+1)+1)/5、下降鎖p_i+1=2^h_i5^t_i p_(i+1)、末端1。H_i=Σ以前h、T_i=1+Σ以前t、M_i=2^H_i5^T_i、S_i=Σ以前M_i≤M_i−5。n=m+1−H_i>0、D=5^T_iならDp_i=A2^n+R、R=(1+S_i)/2^H_i∈(0,D)、x=A2^n modD、R=D−x。2^n>2Dではh_i=v2(R+D)<n、飛ばす中間残余(R+D)/2^jは偶数。初期A2^(m+1)≡1 mod3、x≡4 mod5、以後2倍で両者の符号反転によりA2^n≡χ5(x) mod3（χ5は5法二次指標）。p_i≡1 mod3ならx偶数かつx≡χ5(x) mod3。T≥2のbad集合（偶数xで合同不成立）はx=6を含む。ord_(5^T)(2)=4·5^(T−1)（LTE）。g_Tは全単元の2倍周期上bad最大巡回gap。T=1ではA2^n≡19 mod25が周期20、x=4,R=1,h=1,t>0を強制するので割当区間長≤20。K=bit_length(2·5^W0), W0≥W、n>Kの下降区間をTに割当、各Tは連続でT≥2長さ≤g_T−1。従って

    s≤2[K+20+Σ_(T=2)^W0(g_T−1)]−1≤2[5^W0+K+16−W0]−1.

任意の固定W0に対する全指数上界（多葉、可変Wの一様上界ではない）。g_T=O(T)は未証明。

**C**：C++17順/逆2倍走査T=2..12、各244140620残余、全11周期一致。W0=12でs≤1075。範囲内の奇数s≥7,5∤s全428候補：238 mod3排除、189真の約数証明、局所生存s=11の[397,199] W=3のみ、528鎖頂点。別Python検証器で全件照合、JSON再生成一致。bash RUN.shを実行してALL_CHARGED_HALF_CERTIFICATES_REPRODUCED、さらに単独再現プログラムも実行成功。

**M/C（局所生存の完全収支排除）**：s=11(a=22)は2^22+1=5·397·2113、D2={397,199,2113,7,151,19}の完全因数分解でX=4,Y=9。D5は3(h=2)と高々7頂点、7,19と13を除く1 mod6素数。F5≤(4/3)∏_(i=0)^6(32+6i)/(31+6i)=211681280/136550757<512/315≤2^10/[625(1+5^(−e))] (e≥3)。最後の局所生存も排除。従って奇数eの原H2では充電一葉⇒W≥13、L2=3⇒X≥14、X≤13⇒L2≥4。L2=3ならW0=X−1でa≤4[5^(X−1)+bit_length(2·5^(X−1))+17−X]−2。絶対a上界未証明、固定X・三葉だけの結果。

- [証明・完全な検査範囲](erdos1052-research/reports/charged_half_20261202/README.md) commit 5652d5e91617deb1a4651df91dd7dafb1201dde0、読戻しblob 27222782ba77ffe02924a6ab033a8458bdaa9ffa。
- [単独再現コード](erdos1052-research/reports/charged_half_20261202/reproduce.py) commit 269cc03c89c9e50e234d1404ec0d6b9b1828c61c、公開blob c7c21ee319b7ed093254fb32509bad9d7c2463ab は実行版と一致、SHA256 2ebf8651b36a7454bcbe5427224bff47b4c483f52e2fdfba35fb9165344cf809。python reproduce.py、C++17 compiler c++（CXXで変更可）。
- ローカルZIP erdos1052_charged_half_20261202.zip：全証明、periods.cpp、audit.py、verify.py、全候補の証明書result.json、verification.json、Lean候補、RUN.sh、SHA256SUMS、台帳差分。元result SHA256 f370966b5dfddf95e3d2813adc459e4fe09435032e3bfc372920ca73bd67f01a、verification 2e7318e00ec1705b456eaa11bd175f7ef802f52d18387cbe4f48ca7bb3a76911。全原本のGitHubアップロードとは区別する。
- **P/O** Lean/lakeなし、算術候補2件未コンパイル・公理未監査。原H2/R2両子、一般多葉成分・可変Xの制御はO。既存宣言数、公式提出、担当、lease、beat/note変更なし。


<!-- erdos1052-transfer-prefix-20261202 -->
## 自動研究追加：完全五進森の適応prefix全探索による移送量下界 X≥16（2026-12-02）

**M/C**：原H2を変更せず、正a,eのexact balance (E)、完全通常素数二源森D2,D5、e≥41、8∤eのみを使用。X=v5(2^a+1)+Σ_D2 v5(p+1)、Y=Σ_D5 v2(p+1)、2^Y<5^X<2^(Y+1)、Y≤a。F(D5)=2^(Y+1)/(5^X(1+5^-e))。b=2^v2(e)∈{1,2,4}。基底源5^b+1の既知完全森は{3}、{13,7}、{313,157,79}、h0=2,4,6、F0=4/3,16/13,320/313。残余商は奇数>1で5と互いに素、完全森は基底と非空・素因数供給が互いに素。b=1では3の重複供給禁止から残余素数は1 mod3、b=2,4では合同制約なし。

X=x固定、y=bit_length(5^x)-1、T=2^(y+1)/(5^x F0)、L=T·5^41/(5^41+1)。残余F_final∈[L,T)、全二進予算y-h0。増加順のprefixで未親付け根集合R、最終ラベルm、残予算H、積Fを保持。次の頂点pはp=2^h5^t∏_(q∈C)q−1、C⊆R、1≤h≤H、t≥0。基底の再使用を禁止し根を(R\C)∪{p}へ更新。H>0,F<Lの場合、F(1+1/p)<TとF_final≤F(1+1/p)^H≤F/(1−H/p) (p>H)から

    max(m+1,floor(F/(T−F))+1) ≤ p ≤ floor(H L/(L−F)).

p≤Hも上界は自動成立。したがって既知prefixごとに真に必要な有限次頂点区間を全列挙でき、最初から指数や全素数の最大値を仮定しない。H=0で5^e=F/(T−F)の整数冪と分岐条件を検査。F≥L,H>0または資源制限ではOPEN扱い。素数候補は真の素数が必ず通過する試し割り/強合同合成数証明でのみ除外（通過ラベルの素数性は主張しない）。全45行 x=1..15,b=1,2,4でOPENなし、全範囲排除。ゆえに **X≥16、Y≥37、a≥37**。任意葉数・両奇偶、R2圧縮仮定不要。旧L5=2条件付き下界の再計上ではない。絶対a上界は未解決。

**C（実行済み）**：167472 prefix、99929展開、43413空区間、24130終端、806027候補、638582合成数証明拒否、167445通過候補。最大必要次頂点cap 43329734923413、最大通過ラベル12207031249999。資源制限・未処理枝0。独立実装（反復部分集合列挙、直接べき剰余、整数交差積）で全行・個数・最大値一致、90生成対照、JSON再実行一致。再現 python audit.py > result.json; python verify.py result.json > verification.json。RUN.shで再現済み。**P** Lean算術候補2件、Lean/lakeなし、カーネル未受理・公理未監査、既存監査宣言加算なし。原H2・R2両子O、担当変更・公式提出・beat/noteなし。

- [証明・詳細](erdos1052-research/reports/transfer_prefix_20261202/README.md) commit 9c092f61e63cc30832c0fef1664d61820bf2d52a、blob 2ce332eaa048e7fb6d6ba615feebd55f44cf8c89（公開版はローカルREADMEの要約）。
- [実行コード](erdos1052-research/reports/transfer_prefix_20261202/audit.py) commit 3058f05e2f0bbd4abfc92f1cc4575a44321dc115、blob 91c5a262f8ca2b5f087cf188a11d7adde85b0f13。
- [独立検証器](erdos1052-research/reports/transfer_prefix_20261202/verify.py) commit fa5046a762c32f2b9c555dd064ad2d85662324cd、blob d826ae039c17e2f8c02d7e77dc9d2b47910c1946。
- [検証ログ](erdos1052-research/reports/transfer_prefix_20261202/verification.json) commit 92eaf099b558098fa1fbd0761f4adc4b9920262e、blob bf6a586d37f964d4d5cdc581abac225c641e27a4。
- [Lean候補](erdos1052-research/reports/transfer_prefix_20261202/Erdos1052TransferPrefix.lean) commit e8075459bb0d82541b21dffd40ebf88fa33e2b91、blob b3b686c61af78bcf4c338adbb0130e296fe76bdf。上記コード2件・ログ・Leanの4blobを実行/作成原本と読戻し照合済み。詳細result.jsonはローカル原本（SHA256 5be075a330857688a2fb4ce711696309d676ab4f2babdcbe5e99cbc9af9bddd7）で、公開コードから再生成可能。原本ZIP erdos1052_transfer_prefix_20261202.zip、SHA256SUMS同梱。
- 開始時台帳a06dfa0447aac0b7880b965ac459ee53a148d35d、索引767ae5a501c00e6b6d3e83548d645cf2962ed5c3、統合target b4cacd7f1dd8fc29de375938c713eb77fdb3a623、verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b取得。親 #42923 merged、R2 #169273 open/unmergedを再確認。
- 前回手動側の[原始半因子研究報告](erdos1052-research/reports/primitive_halves_20261201/README.md) はcommit e2f806f31732125fc3c1f9df0616a4573bad9598の公開README（blob a369e420d3f7847e8016839632088ca96e6f57ecを前回読戻し）。ローカル primitive_halves ZIP SHA256 a201a6f3b2e66b253d764c5ca1990921c669754fb3ff9a78e8daa73e0b605716 と charged_half_20261202 ZIP a4a01cc04e1ef8f3daee8850c538eb92c64c1833230bca0e34cf4c0c2f5f448d の原本チェックサムを照合し研究内容を確認。後者の公開は今回未確認、原本の全件公開と取り違えない。既存のanchored binary cutの一般非退化結果を前回の旧例外評価より優先。旧成果の検証数は再加算しない。

次：残予算別のtailを精密化してX≥16以降を探索し、Xまたはaの構造的絶対上界へ接続する。単なる有限指数合同篩いではないが、今回も全称a上界には未到達。


<!-- erdos1052-gap-automaton-20261202 -->
## 自動研究：偶数長1-run言語と区間分割による周期上界（2026-12-02）

開始台帳 c1afebdcb53889ae366875408f7f3088174d3a85、統合2e097d213e8b7e4447bcde38f84bdfc2da48dc40のverification ee24362a12ed5cbbbe79c43cde056f109b5d0f9bを取得。公式還元PR #169273 open/merged=false/mergeable=false を取得。公式受理とは区別。前回charged_halfの全称capを利用、既存監査宣言・前回428候補の再計上なし。

**M**：元(E)、奇数e、a=2s,s奇数≥7,5∤s。5で割れる半因子が一葉の場合の前回cap s≤2[K+20+Σ_(T=2)^W0(g_T−1)]−1、W0≥W、K=bit_length(2·5^W0)。非充電側は2葉以上かつW_u≥1、X=W+W_u。D=5^T,T≥2、χ(x)=±1は5法二次指標、bad=偶数単元xでx≠χ(x) mod3、g_T=2倍単元周期のbad間最大距離。x_(i+1)=2x_i−Db_i,b_i∈{0,1}、x_(i+1)≡b_i mod2、χ(x_(i+1))=−χ(x_i)。z_i=x_iχ(x_i) mod3ならz_(i+1)=z_i+Db_iχ(x_i)。非bad偶数状態のz=1なので、非bad状態列の連続する0キャリーの間の1-runは偶数長（初末の1-runは例外）。長さkのこの言語の語数はF_(k+3)−1（最初の0以降は0/11タイル、末尾1も可、F_0=0,F_1=1）。k=bit_length(D)でkビットのキャリーはfloor(2^k x/D)を符号化し、整数初期値に関して単射。最大非bad列g_T−1中のmax(g_T−1−k,0)個の窓が相異なる許容語なので g_T≤k+F_(k+3)。任意正kなら g_T≤k+1+ceil(D/2^k)(F_(k+3)−1)。φ=黄金比、α=log₂φよりg_T≤k+φ³D^α。従って一葉充電半因子の全称s上界をO(5^W)からO(5^(αW))=O(3.0567102507…^W)へ改善、W≥log(s)/(αlog5)−O(1)。L₂=3ならa=O(5^(αX))。g_T=O(T)、Xの絶対上界、一般多葉・偶数eは未証明。

**C**：C++17 generatorは初期整数区間+mod30 mask、独立verifierは現在値の等差数列(差30の倍数)を分割して全初期単元を厳密被覆。T=2..12の最大gapを再現、T=13..16の新最大gap=90,96,102,110、達成開始値=230017759,380678659,23808212791,123945023327。全周期サイズ合計152587890620は暗黙被覆であり個別全走査ではない。generator区間ノード66363147/直接開始88555125、verifier等差数列ノード43436064/直接開始242116298。独立language_auditで全524287語(length0..18)、小T全390620遷移、43411良好0端点対、15gap上界・達成値照合。W0=16,K=39,Σ(g_T−1)=883よりs≤1883。752候補(奇数s≥7,5∤s)の強制算術鎖938頂点、421 mod3、330真の約数排除、局所生存1(s=11,W=3,[397,199])。前回428は包含、今回追加324候補。前回a=22の完全D2とX=4,Y=9、F5上界211681280/136550757<512/315を独立再確認し大域生存0。有限上界の外も前回capにより排除。従って奇数eの原H2で充電一葉⇒W≥17、L₂=3⇒X≥18、X≤17⇒L₂≥4。一般H2の絶対上界ではない。

- [証明と検証範囲](erdos1052-research/reports/gap_automaton_20261202/README.md) commit 63e51d8e9925c13371d00716bf34777b899c5499、読戻しblob 420c759e4934dc1e6c7677aa5db988fb2b743cdd。
- [単独再現コード](erdos1052-research/reports/gap_automaton_20261202/reproduce.py) commit 4ab865ef5c956ef7f244d44133fb13282a9f38ae、読戻しblob 2d3a3f5389dc6563fd084d8980fa915cf0c22681 は実行版一致、SHA256 c7c28e594a21e4560ad6eb4c4ededabda659b0feb6ddeefc445251d95985dbc2、実行結果SHA256 1fbf5d1cfacdd2f9261f3387bedd58de673ab25b2eba741f35a3a8c4e0fe8974。python reproduce.py（C++17 g++）。
- ローカル原本 erdos1052_gap_automaton_20261202.zip：gap.cpp,verify_gap.cpp,audit.py,verify.py,language_audit.py,両TSV,全候補result.json,検証JSON,README,再現コード,RUN.sh,Lean候補,台帳差分,SHA256SUMS。bash RUN.sh実行 ALL_EVEN_RUN_GAP_CERTIFICATES_REPRODUCED、単独再現も成功。初回verify.pyの旧5列tuple unpackingエラーは6列に修正し再実行成功。全原本のGitHubアップロードとは区別。
- **P/O** Lean/lakeなし、normalized_update/zero_carry_even の2算術候補未コンパイル・公理未監査。新規Kゼロ。原H2、R2両子、一般L₂/L₅/X上界は未証明。公式提出・担当・lease・beat/note変更なし。次は多葉半因子や可変Xへの制約と、周期間隔のより強い理論上界。


<!-- erdos1052-no-carry-20261202 -->
## 自動研究：二進半因子の移送量無繰上げ定理・純二進半因子ギャップ（2026-12-02）

開始台帳 a64e9a7172ad8fff70358d34982fbbcc2bf7e59d、索引2fc67640c0391a84fd898e0c352604f87f082548、統合2e097d2のtarget b4cacd7f1dd8fc29de375938c713eb77fdb3a623、verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b、先行X下界の検証bf6a586d37f964d4d5cdc581abac225c641e27a4を読取り。既存監査宣言数を増加させない。

**M/C（両e奇偶・a≡2 mod4）**：正指数a,e、元の完全収支(E)、一意供給完全二源森D₂,D₅、源5付値≤2、e≥41、8∤e。X=v5(2^a+1)+Σ_D₂ t、Y=Σ_D₅ h=floor(X log₂5)、2X≤Y≤a、T₂=5^X/2^Y∈(1,2)。a=2s=4m+2,s=2m+1、互いに素なA±=2^s±2^(m+1)+1。W±=v5(A±)+各半因子完全森のΣt、H±=Σh、R±=A±/2^s、U±=2^(H±−s)5^W±=R±F±、U+U-=T₂、U+>1。U−<1ならm≥3のとき1/2<U−=5^w/2^j<1、1≤w≤X、1≤j≤3X、δ=1−U−<2^−m。Matveev（DOI 10.1016/j.jnt.2020.05.005 Theorem2.1、10.1007/s11139-025-01306-0 Theorem1）2対数・次数1、C=2^33の安全定数でm<C(1+bitlength(3X))。2X≤aよりX<2^40,a<2^41。厳密対数区間から有理近似4332386572582/1865857337323,339/146,65/28を順次使いa≤170,38,26、X≤85,19,13へ縮小。w≤13でδ≥3/128、m≤5,a≤22。小さいa=2,6,10,14,18,22の閉包を完全試し割りし、一意供給ならX≤4。X=1..4,b=1,2,4の独立完全prefix12行を整数試し割りとsmooth-subset生成で再確認し、H2のe≥41で全除外（既存X≥16の一部再検証であり新規排除と数えない）。従ってH2でU−≥1。W+=0ならU+≥2で矛盾。W−=0ならU−=1,H−=s、既存Lean no_unary_uncharged_half（UnaryArithmetic.lean blob cd9a2c6d7deea2813e68b4f448edbfcddf981b19）により5-free半因子森は2葉以上。純Mersenne葉のh≥m+1よりH−≥2m+2>s、矛盾。両W≥1、両U∈(1,2)。y(k)=floor(k log₂5), f(k)={k log₂5}とするとH±=s−y(W±)、X=W++W−、y(X)=y(W+)+y(W−)、f(X)=f(W+)+f(W−)。正の無繰上げ分割の存在は「ある1≤k<Xについてf(k)<f(X)」と同値。したがってfの全厳密下方記録Xを排除。無理数性と鳩の巣原理で記録は無限。a≡2 mod4ならe偶奇もL,Kも制限不要、奇数eは既存K01でこの枝。既存X≥16と合わせX≥17,Y≥39,a≥42。これは全Xの一様上界ではない。

**M/C（奇数e・任意葉数）**：5-divisible側予算Wc、他方Wu。両正でT₂<3/2（D₅に3）。無繰上げ定理でWc=2,3の規格化25/16,125/64を排除。Wc=1なら全通常頂点t=0、3法でh奇数。葉7,31,127以外はh≥13（511,2047合成）、全高葉の経路上界V=3072/3071。m≥16では必要F_c=(5/4)/R_c∈[2147483648/1718013133,16384/13107]。子一つ選択で上向き経路分割、各継続の最小p≥rなら積≤(r+1)/(r−1)。13無し、13と31、103と127、103有127無、103無の5場合について実際の子の一意供給、奇数hの最小親、Mersenne葉寄与でF_cをこの区間から厳密分離。5有理比較と強制合成因子を独立照合。m=3..15,5∤sの11半因子を試し割り閉包しWc=1を排除。ゆえに奇数eの原H2で任意葉数に **Wc≥4,Wu≥1**。先行充電一葉Wc≥17と三葉L₂=3⇒X≥18はより狭い仮定での別結果として維持。

**C**：audit.py 2回JSON byte一致。3有理近似を2独立対数区間、250992緩和借入算術対、50000記録、1999000順序付き分割（999730無繰上げ）、6小さい二進源、12低X行、165直接整数候補走査、11prefix、8素数拡張、5純半因子ギャップ、11小さい充電半因子を検査。verify.pyは独立対数級数・固定整数区間・素数sieve・交差積・smooth-subsetによる再検証。bash RUN.shでALL_NO_CARRY_CERTIFICATES_REPRODUCED。厳密下方記録X≤50000は1,4,7,10,13,16,19,22,25,28,87,146,789,1432,2075,2718,3361,4004,12655,33961。証明はこの範囲に限定されない。先行12行再検証を新規成果数に加えない。

- [証明・適用範囲](erdos1052-research/reports/transfer_no_carry_20261202/README.md) commit d957adc80df5490bff0d0b6f62e6e4de5e1c1db1、公開blob 1bb239ece43c3507da45bb6c6c0d7215daa50cb1（ローカル完全版の要約）。
- [実行コード](erdos1052-research/reports/transfer_no_carry_20261202/audit.py) commit 6292e2f58b0685263333870edc4a7255e130e435、blob 8ae202ae264ba5353f102faac97fb94530d7b7b6。
- [独立検証器](erdos1052-research/reports/transfer_no_carry_20261202/verify.py) commit 48607fb66d5e8e0e10eb1f9d745b99382079ec49、blob 09cd268f4241d6497ea3262250c21db9c79ccdb3。
- [検証ログ](erdos1052-research/reports/transfer_no_carry_20261202/verification.json) commit b20edea8dd261e214f4b2d9778cebb46338be06f、blob 13c3c72be0bef402f57e33547246695ab3a0ef9b。
- [Lean候補](erdos1052-research/reports/transfer_no_carry_20261202/Erdos1052NoCarry.lean) commit 4d937ac04e2da3cccb066887ca4dcb82c4bf3262、blob 727a8dbe9886a82e4c4b58910c04a81a5f6b4c9a。4コード/ログblobをローカル版と読戻し一致。python audit.py > result.json; python verify.py result.json > verification.json。result.json SHA256 f7d0bd497cede827960889ed18ff24af120a6387fb62d63aae57ce7db4454869。全原本ZIPはローカル保全、ZIP全体の公開とは区別。
- **P/O** Lean/lake無し、床和と5数値不等式の6候補は未コンパイル・公理未監査。Matveevは外部紙上入力。原H2、R2両子、全X/aの絶対上界、a奇数と4|aの枝は未証明。無繰上げ可能なXも無限にあるので、記録排除を有限性と誤認しない。次：両半因子の規格化移送量が同時に互いに素な通常素数森で実現可能かを制御。担当・lease・beat/note・公式提出変更なし。


<!-- erdos1052-binary-representative-cap-20261202 -->
## 自動研究：二進代表付値の例外数による明示上界（2026-12-02、未反映分回収）

開始台帳8263f4208dbd1f68ccf78e36f5e15020323e6096。前回公開README commit c44046d86066a23121742f6c44e33f6be34a8546 をblob 0d2c5315da9dd5c906095e866284c52ec2aaeae3、独立検証器commit c13e549e730e655a217fe8ed196e18ce9f3143b6をblob d7bb345179b428683fe6dbd8ae706548747a1ece（ローカル実行版一致）として今回読戻した。ローカルZIP SHA256 36e9a56a9dd94dfe5f5e36014d6ddfd345d6b300b55277fe94b24319ff9f9d73、SHA256SUMSとbash RUN.shの再実行成功。前回の結果を新規K/C成果として重複計上しない。

M：完全収支(E)でh1≡1,h3≡3 mod4の正代表を選び、二進森の子数≤1,t=0,h奇数,h∉{h1,h3}の数の最小をBとする。X+B≤QならL≤L0=Q+3、葉・分岐・混合・B頂点・{3,p≡2 mod3}とその親の集合Aは|A|≤3Q+10。良好一子区間のmod5遷移1→1(h1),1→2(h3),2→3(h1),3→3(h3)から倍率変化を含むcritical頂点数≤18Q+60。固定倍率伸長は開始素数bを法としたaffine置換でbステップ未満。c(H)=H(H+1)^H、H0=2、H_(i+1)=(4L0+3)2^(3Q)c(H_i)^L0 とすれば完全prefix有理gap・尾部から2^a≥H_(i+1)なら(H_i,H_(i+1)]にcritical必須。従って2^a<H_(18Q+61)。逆X+B≤aにより原H2のa一様有界⇔X+B一様有界。後者O。両奇偶、葉数・代表値の上限を追加仮定しないがQは条件。前回audit3000森、独立6388森、全JSON一致、3算術Lean候補未コンパイル。詳細[公開報告](erdos1052-research/reports/binary_representative_cap_20261202/README.md)・[検証器](erdos1052-research/reports/binary_representative_cap_20261202/verify.py)、原本ZIPはローカル保全。新規公理・公式提出・担当変更なし。


<!-- erdos1052-prime-power-budget-20261202 -->
## 自動研究：3-free純二進森の一様ギャップと指数素因数重複回数の上界（2026-12-02）

開始台帳8263f4208dbd1f68ccf78e36f5e15020323e6096、索引dd251686472f75758010a72fb4cc1a36868579e4、統合2e097d2 target b4cacd7f1dd8fc29de375938c713eb77fdb3a623、verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b取得。前回代表数capのREADMEとverify.pyの公開読戻し、ローカルSHA256SUMSとRUN.sh再現成功。既存の奇数e prime-power asymptotic結果等を再計上しない。

**M**：3を含まない完全一意親普通素数森で全t=v5(p+1)=0なら全p=1 mod3、h=v2(p+1)奇数。子一つ選択の経路分割で各葉からの積≤(p+1)/(p−1)。p=3 mod5の純一子親は倍率≥8かつ同剰余、分岐倍率≥14なので上方tail≤A(p)=1+1/[7(p−1)]。葉7から13,103の有無により経路積≤max(128/111,152/123,(128/103)A(103))=45760/36771。葉31から61,487の有無で≤max(28/27,224/213,256/243)=256/243。葉127≤64/63、他のMersenne葉h奇数≥13の積≤3072/3071。従って任意頂点数・任意大きさで

    F<=767725404160/576249850323<4/3.

詳細の全場合・純tail算術はREADME。元(E)のa=b u,b=2^v2(a),u奇数の完全円分成分Q_d=Phi_(2bd)(2),d|u、W_d=v5(Q_d)+子孫Σt、ΣW_d=X。c=d/rad(d),x=2^(bc),ε=μ(rad(d)),R=Q_d/2^(bφ(d))。既存Mobius積の区間1−1/x<R<x/(x−1)、sign(R−1)=ε。正符号の場合最小素因数rの逆因子と他正項の尾部からR≤1+1/x（d>1厳密）。W=0なら正符号F=2/R≥4/3なので3が必須、全二進森に高々一つ。負符号ではF=1/R。

奇数aならQ1=3、9供給禁止と11→3から3,5∤a、全素因数≥7。他のpacketは3無し。負平方自由dでは純F≥95/64>4/3。負非平方自由dではc≥7奇数、純Mersenne葉h≥c+2なのでF≤1/(1−2/(3x))、一方normalized lower boundからこれより大きい。正符号も純ギャップで排除。従って全d>1でW_d≥1、**τ(a)−1≤X、Ω(a)≤X、a≤P⁺(a)^X≤P⁺(a)^e**。

b≥2, q奇素数,q^j|uのpacket、M=b q^(j−1)偶数、x=2^M。純ならF=(1+1/x)/(1+1/x^q)、葉h>M。葉2^(M+1)−1が無ければF≤1/(1−1/(3x))、(1+1/x)(1−1/(3x))>1+1/x^3から矛盾。従ってW=0ならM+1素数。r=min prime(b+1),ℓ=min prime(br+1),D_b=max(r−1,ℓ−1)≤b(b+1)。q≠rのj=1+k(r−1),k≥1、q=rのj=2+k(ℓ−1),k≥1でM+1合成、W≥1。該当j数E_qならm_q≤(r−1)(E_q+1)又は(ℓ−1)(E_q+1)+1。k=ω(u)≥1の正平方自由packet2^(k−1)は上のj≥2と別、高々一つ純なのでX≥ΣE_q+2^(k−1)−1。**Ω(u)≤D_b(X+1)+1、a≤bP⁺(u)^[D_b(X+1)+1]**。u=1は空積。両e奇偶、L,K,B不要だがbとX,P⁺の上界が必要。

奇数eなら既存a=2s,3∈D5。9|sなら109|2^18+1,11|110,3|12の再供給（既知）でv3(s)≤1。q≠3はord_3(q)≤2の周期、正平方自由packetは全て有料。k=ω(s),c=1_(3|s)で **Ω(s)≤2X−2^k+2k−c≤2X** (k≥1)、s=1は自明。a≤2P⁺(s)^(2X)≤2P⁺(s)^(2e)。固定X発散列ではP⁺(s)→∞が必須。絶対上界は未証明。

**C**：audit.py/verify.pyを再実行してJSON完全一致、ALL_PRIME_POWER_BUDGET_CERTIFICATES_REPRODUCED。1005 normalized packet、360 even prime-power gap、106 odd-a packet、35小quotient試し割り、4960周期、5000一般偶数b予算、10000奇数e予算。独立SPFで1005 packet、9997 gap、3120 Fermat周期、78000重複回数、17981純根候補・59純木・64全小根合併・5000合併試験。3既知balance対照はH2外。単独reproduce.pyの出力もverification.jsonと一致。**P** Lean/lakeなし、4算術候補未コンパイル・公理未監査。新規Kなし。旧代表capは別条件。原H2/R2両子未証明、担当・lease・beat/note・正式提出変更なし。

- [公開README](erdos1052-research/reports/prime_power_budget_20261202/README.md) commit 0a5a8a06e3bfcc734bab1a5ebf9c7cee30dd086f、blob 337e14192100397bb40bacfb9515b8969cf0e82c。
- [単独再現コード](erdos1052-research/reports/prime_power_budget_20261202/reproduce.py) commit d64c5925df7b2158a1764666e57c259e1f7b845b、blob e355f2ae61235c1367e1108d610503e4a144399b、読戻し実行版一致。python reproduce.py。ローカル原本ZIP erdos1052_prime_power_budget_20261202.zip、SHA256 e019a38e768f5dd940f7eaee4e017f6cfe52d33ec0c9a2dc34b29a9ccf9385ea に詳細証明・全コード・JSON・Lean候補・SHA256SUMS。全原本のGitHub公開とは区別。
- 次：有界Xでなお残る巨大素因数とv2(a)無界の場合を排除する。重複回数の上界だけでは全称a上界に達しない。

<!-- erdos1052-pending-report-readback-20261202 -->
## 先行未反映原本の確認（2026-12-02）

今回、[離散移送量の報告](https://github.com/miracleyacchi-lab/open-math-agents/blob/c94988abe9fd5429b215b0ce5b15b5e3c392cd05/diagnostics/erdos1052-research/reports/discrete_transfer_prefix_20261202/README.md) をblob 6726b18b774e28d05c9b7ca95770c9b64de0f6fe、[二アンカー付値併合の報告](https://github.com/miracleyacchi-lab/open-math-agents/blob/2b661a5bfec318d738db1f6513bd71e441e87ed2/diagnostics/erdos1052-research/reports/anchored_valuation_merge_20261202/README.md) をblob 130b75038d59f703022ef4f4e9d721e1902744de として取得成功。先行の固定Xでの五進源有限性、X17,18の排除、固定X,L2でa=O(N2^L2) (w>0) は再計上しない。今回は公開READMEの確認のみで全コード・ログの公開照合ではない。先行group_no_carryの公開未確認も維持。原本3件と個別台帳差分をローカル保全：group_no_carry ZIP SHA256 9f4fbca973995f3641bb75802146f82e9365aba6f59dc19a20b1d46eeb0a0474、discrete_transfer_prefix ZIP e6e2cfbb1d8689c20ce0f526835ce10233c06a45054615833fda420da3ab01a8、anchored_valuation_merge ZIP e631dfe4952f6f3c94e43430f3a591a57cc5af86e82611a2f5e30c8a66f55185。個別差分の完全反映・全原本公開とは区別する。

<!-- erdos1052-rational-ray-20261202 -->
## 自動研究：純一子素数経路の極限無理性と高域一経路の有効排除（2026-12-02）

開始台帳 db71640befedbbf84919622bc5cb1e246fe66c18、索引 e2eb1fd0977660536859b35816ed6d56addc8e08、統合2e097d2のtarget b4cacd7f1dd8fc29de375938c713eb77fdb3a623 とverification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b 取得。#42923 merged、#169273 open/unmerged。既存K25一様尾部・no-carryを利用し旧K/Cを加算しない。

**M1**：純一子無限素数経路 p_i=2^h_i p_(i-1)−1,h_i≥1、B_i=Σh_j なら p_i/2^B_i=p0−Σ2^(-B_j)、積F_i=2^B_i p0/p_i。極限F=p0/(p0−S)、S=Σ2^(-B_j)∈(0,1]。F有理ならSの二進語は最終周期（dyadicのall-ones表現も含む）。無限に1があるので周期中の1の直後から一周期の写像 x↦2^k x−C が固定。開始奇素数p法で置換、0に高々p回で復帰し後続の大きい素数がpの倍数、矛盾。hの値や種類の有限性を仮定しない。

**M2**：H≥3,W≥0固定、T>0既約分母偶数。完全一意供給普通素数森SでΣt≤W、H超頂点が祖先順で全て比較可能（一つの連続経路または空）なら、計算可能な正有理δ(H,W,T)で |F(S)−T|≥δ。全低域prefix・未親付け根・残t予算を列挙。各node F!=T（Fの既約分母奇数）、d=|T−F|/2。F>Tなら停止。F<Tで誤差<dの継続の次頂点qは経路積≤(q+1)/(q−1)から q≤1+4F/(T−F)。有限範囲の素数とsmooth multiplier/子部分集合を全列挙、既存高域頂点があれば必ず子に含む。無限枝ならq→∞によりF→T、正tの頂点と低域根の付加は有限、最終純一子となりM1矛盾。Königにより探索木有限。全node dの最小がδ。資源制限はOPEN。葉数・h値・代表数の追加上界なし。

**M3**：元(E)・二源森のX,Yで T_X=5^X/2^Y∈(1,2), Y=floor(log2(5^X)), F(D2)=T_X/(1+2^-a)。固定H,X0に対し十分大きいaかつX≤X0ならD2にH超の比較不能2頂点が必須（全a/e奇偶、w=0も可）。a=2s=4m+2では既存no-carry W±≥1,W++W−=X、F±=T_(W±)/(1±2^-m+2^-s) から誤差<4·2^-m。各半因子独立にM2を適用、固定H,X0・十分大aで両半因子各2頂点、計4頂点が互いに比較不能かつH超。単なる葉数下界ではない。K25による対角極限では各半因子は無限葉または異なる無限上方経路≥2（有限葉なら有限本の経路の合併、一経路の高域ならM1矛盾、有限森は分母奇数）。多経路の無理数積が有理にならないとは言えない。

**C**：H=3,7,13,19,31,43,61、W=1..20の全140行CLOSED。14690 nodes、6104 edges、最大次素数cap 865780166、深さ6。独立低集合全列挙・素因数分解・BFS・整数交差積で全行、δ、件数、最大値一致。m閾値最大30、従って原H2でa≡2 mod4,X≤21,a≥122なら各半因子に61超比較不能2頂点。全a/e奇偶でX≤20,a≥30ならD2に61超比較不能2頂点。新規X排除なし。周期監査2106語、10530復帰証明、526204再帰step、最大周期100・復帰17。bash RUN.sh -> ALL_RATIONAL_RAY_CERTIFICATES_REPRODUCED、JSON byte一致。**P** Lean/lakeなし、1算術候補未コンパイル、公理未監査、新規Kゼロ。原H2、R2両子、X/a絶対上界O。公式担当・lease・beat/note・提出変更なし。

- [証明・再現手順](erdos1052-research/reports/rational_ray_20261202/README.md) commit b922a20a6044e15afb0a3d9935abbe92e3e2d498、読戻しblob 6e218a4ec214a26da2767bd352637e591aed6e03（ローカル全文の要約）。
- [実行コード](erdos1052-research/reports/rational_ray_20261202/audit.py) commit 5a8a568f0baa505049d41d5fe52c3b9022538a28、blob f0e1fb550c961e28106316c0c376e08d5704e6c1。
- [独立検証器](erdos1052-research/reports/rational_ray_20261202/verify.py) commit c28544c92b38302bbf06835c587780d3fe1efee1、blob cded47537882839603387c5644e4186cf95346b1。
- [周期監査](erdos1052-research/reports/rational_ray_20261202/periodic_audit.py) commit bf01c65db382a0b946764d7753bd7c4ebfc18ca7、blob 23462563879af56e281989570c739b86a7b2cbf8。
- [独立検証ログ](erdos1052-research/reports/rational_ray_20261202/verification.json) blob 81ff3a6de8e9420064f5110a4f607d813b1b44e4、[周期ログ](erdos1052-research/reports/rational_ray_20261202/periodic_verification.json) blob 08d1d4dd16672452b4721b188e2ac2e58304cae4。5コード/ログblobをローカル実行版と照合。再現 python audit.py > result.json; python verify.py result.json; python periodic_audit.py。result.json SHA256 d1eaa84636dacf5816cc59bf20345c803d43f29bad6c3bae6aa966bf0eff7c81。全原本ZIP erdos1052_rational_ray_20261202.zip、全公開とは区別。次：複数純経路の積の有理性、移送量X無界を制御。


<!-- erdos1052-even-packet-digits-20261202 -->
## 自動研究：偶数五進指数の全円分成分に対する二進付値下界（2026-12-02）

開始索引f2984440e677a63b4fa861a7659303bedc4fc32c、台帳4ed99d236990bbe6e13347c9a63492de610e17bd、統合2e097d2 target b4cacd7f1dd8fc29de375938c713eb77fdb3a623、verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b取得。親#42923 merged、公式R2 #169273 open/unmerged、head 1a2101e6b3a825c81fa03d9e12a48ce3e400ed95（1 changed file）。既存K11の根/葉数下界tau(u)、K25、先行離散prefix・rational-ray・付値併合を照合し旧K/Cを加算しない。

**M（全称紙上証明）**：元(E)、一意供給完全二源森、e=b u偶数、b=2^v2(e)>=2、u奇数。各d>1,d|uのQ_d=Phi_(2bd)(5)の完全森でH_d=Σh。根は全てh=1（ord_p(5)=2bd）。c=d/rad(d), k=bc偶数>=2, eps=mu(rad(d))=±1。Mobius積の最小非零添字c、他は>=3cより Q_d≡1+eps*5^k (mod 5^(k+2)), v5(Q_d−1)=k。h=1葉はL(t)=2*5^t−1でt偶数>=4、h=2葉は3または4*5^s−1(s正奇数)。H<=4なら最大4頂点。全1〜4頂点・全根数・全h配分・鎖/分岐形状を分類し、mod5の不一致、初項係数±2/±8、または最初の2桁の規格化係数4,6,−4,−6,16,−44 (mod25)で排除。同じラベルを要求する場合も供給一意性で排除。全指数、任意葉数、任意素数サイズに対し **H_d>=5**。H2ではb=2,4の基底予算h0=4,6、全packet森の互いに素性から

    Y >= h0+5*(tau(u)-1),
    tau(u) <= 1+floor((Y-h0)/5),
    Omega(u) <= floor((Y-h0)/5).

Y=floor(log2(5^X))<=a。X/aの絶対上界ではない。さらに最小根tは根数奇なら0、偶なら<=k。平方自由dではk=b<=4なので最小根は内部頂点（小h=1葉9,49,249は合成、1249はord_1249(5)=624で2-part不一致）。5|d又はord_d(5)>kでも最小根は内部。H_d>=5の証明はこの最後の補助条件不要。

**M（終端逆算）**：B素数、A>0,B|A、J>1とm_i>1はB-unit、p_i=m_i B^t_i−1>1でB-free、J prod p_i=A B^Σt+1。min t<=v_B(J(-1)^r−1)、最小が一意なら等号。最小群を代入してJ,Aを更新、残りに再帰。相異なるtは固定順序ごと高々一解、全体r!候補。二根では異なるtはv_B(J−1)を最小とし他方を一次方程式で、等しいtはD z²−J(m1+m2)z+J−1=0で逆算、合計高々4代数候補。旧鎖逆算と合わせH=2終端に統合。一般r根をH>2探索へ統合したとは主張しない。

**C**：H=1..4,t=0..16の2069546緩和整数付値ベクトルで二桁条件生存0（全称証明とは別）。1002円分modular検査、764位数例、7小packet試し割り。終端9129例（6329植込み）、857125独立総当たり、2801二根旧新照合。新規 **X=20,b=2排除**：従来prefix6261状態、41700ラベル、35440合成証明、936終端、maxcap8269187261、未処理0。独立Fraction/部分集合/べき剰余/指数二分探索で全件・最大値一致。改良終端4949状態、31693ラベル、26745合成証明、951二根終端状態、352572割当で同じ分岐全排除。X20,b=1,4は35001状態でOPEN、X20全排除ではない。旧X18,b4の再検証は新規排除に数えない。H5の有限緩和生存あり、H>=6を主張しない。RUN.shで全主要JSON再現、ALL_EVEN_FIVE_PACKET_AND_TERMINAL_CERTIFICATES_REPRODUCED。**P/O** Lean/lakeなし、算術候補3未コンパイル・公理未監査、K増分0。原H2、R2両子、X/a絶対上界O、公式提出/担当/lease/beat/note変更なし。

- [証明](erdos1052-research/reports/even_packet_digits_20261202/README.md) commit f0f16daf405d85283c46b8892f0f63df89a6e894、読戻しblob 200b8870f963ce0355adafe20e8f6ac459cdca41（ローカル全文の圧縮版）。
- [単独再現プログラム](erdos1052-research/reports/even_packet_digits_20261202/reproduce.py) commit 86acfd94280f42b9fac5c0148cc4ba26670d6e00、blob c064fdaa6403ac2d58fcd993605e564cf6f710c3（実行版一致）、SHA256 e5442e7024b96f1a3810429138117ccb1dca3159e51263701b70373e294c6810。
- [検証ログ](erdos1052-research/reports/even_packet_digits_20261202/public_verification.json) commit 48952d84643fbe256fa72a1706c073587aa6be0e、blob a474f01de487727b40cf53e922b7f069ba62bdd4（実行版一致）、SHA256 80b5109b699c7548809e02d7a4acff57d8805888e1c001a8cd68c25bddd48604。python reproduce.py > public_verification.json。
- ローカル原本 erdos1052_even_packet_digits_20261202.zip に全文・終端ソルバ・旧新探索・全実行ログ・Lean候補・RUN.sh・SHA256SUMS・差分を保存。全文README SHA256 bd80dbe6004fb9a0c678776c00d510dbe2dafe45617079752287df53d678d94a。原本ZIP全体の公開とは区別する。次：H=5残余の完全分類とより高い5進桁の制約、二進源との合計付値収支への接続。


<!-- erdos1052-even-packet-ratio-gap-20261202 -->
## 自動研究：偶数五進指数の非基底円分成分 H>=7 と正符号成分の集合的ギャップ（2026-12-02）

開始索引339bcc4fb2f46197e4c9f4d48ddea502b1286302、台帳8a2c6f982eb402586fa21aef3e7227034cbfb007、先行even_packet_digits README 200b8870f963ce0355adafe20e8f6ac459cdca41、統合2e097d2 target b4cacd7f1dd8fc29de375938c713eb77fdb3a623 とverification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b取得。親#42923 merged、R2 #169273 open/unmerged、head 1a2101e6b3a825c81fa03d9e12a48ce3e400ed95（1ファイル）。既存監査数・H>=5を再計上しない。

M：元(E)の一意通常素数供給完全二源森、e=b*u偶数、b=2,4、u奇数、d>1,d|u。Q=Phi_(2bd)(5)、H=Σh、T=Σt、D=bφ(d)、R=Q/5^D、z=T-D整数。基底F0=16/13又は320/313、h0=4,6。完全森 F=2^H5^z/R∈(1,2/F0)。x=5^(bd/rad(d))、ε=μ(rad(d))、S0=1/[x(x²−1)]、Mobius積から (1+1/x)^ε(1−S0)≤R≤(1+1/x)^ε/(1−S0)、1−1/x<R<x/(x−1)。従ってH=1,2,4,6,8,9,11,13は整数zの隣接二値で全排除。H=3,5,7,10,12はz=−1,−2,−3,−4,−5のみ。H3ならF>192/125、一方3有ならF≤32/21、3無ならF≤(8/7)^3。H5ならF<4/3で3無、11,17も閉包排除。7無なら13無でF≤921600/765049<(32/25)(24/25)。b2は基底が7使用。b4で7有ならh7=3、13無でF≤3840/3059、13有で残りh1のp≥29、F≤480/377、いずれも(32/25)(624/625)未満。以上から **全非基底H≥7、H≠8,9,11,13**、全指数・全森サイズ、b=2,4の原H2に適用。旧H≤4再導出は新成果と数えない。

b2、平方自由d>1、μ(d)=+1ならR≥(26/25)(1−1/15600)>128/125からH7も不可。H=10,12又は≥14。F_H10>A=(1024/625)(24/25)、F_H12>B=(4096/3125)(24/25)。集合的F積<13/8、A²,AB,B³>13/8、よってH10高々1、H10とH12共存不可、H12高々2。r個の正符号平方自由非基底成分ならΣH≥14r−4 (r≥1)、r0なら0。w=ω(u)≥1,r=2^(w−1)−1 とし、
    Y≥h0+7(τ(u)−1) (b2,4),
    Y≥4+7(τ(u)−1)+max(0,7r−4) (b2).
Y=floor(log2(5^X))≤a。τ(u)≤1+floor((Y−h0)/7)、Ω(u)≤floor((Y−h0)/7)。w≥3でb2はY≥70,X≥31、b4はY≥55,X≥24。w≥4ならそれぞれY≥154,X≥67とY≥111,X≥48。全H2のX下界追加・絶対上界は主張しない。

C：26有理端点、4976包絡回帰、399集計対照、16閾値。補助的な平方自由低H剰余監査は子先番号付け全列挙762600試行、178754完了ベクトル、別の重み別非標識木DP26141森。b2,4のH5生存0、H6緩和正準生存3,5（比の証明で全排除、合同探索単独ではない）。全3プログラムの出力を再生成しcmp一致、ALL_EVEN_PACKET_RATIO_CERTIFICATES_REPRODUCED。P：Lean/lakeなし、算術候補3未コンパイル・公理未監査、新規K0。O：原H2/R2両子、X/a絶対上界。公式提出・beat/note・担当変更なし。

- [証明](erdos1052-research/reports/even_packet_ratio_gap_20261202/README.md) commit ec9d18673258dc9bf548ae657ae15eb7c50ed3d7、読戻しblob 57c76fd6e831792fb8b162090bff619013bb432a（ローカル版の要約）。
- [有理数再現コード](erdos1052-research/reports/even_packet_ratio_gap_20261202/ratio_audit.py) commit 517eb05455466fe905feacb153f03f1ff853a832、blob 7e247e3fe4c2354d0a246ef1304cdd4620432459（ローカル実行版一致）、python ratio_audit.py。
- [検証概要と原本SHA256](erdos1052-research/reports/even_packet_ratio_gap_20261202/verification_summary.json) commit 9907a3649d5acea1cd2606973c0645f4a9c3823e、blob 91f5cfd0815bc5ba5d0724fec00a4e6c40a9c66b（原本JSONそのものではない）。
- ローカル原本ZIP erdos1052_even_packet_ratio_gap_20261202.zip にREADME、3コード、全JSON、RUN.sh、Lean候補、SHA256SUMS、台帳差分を保全。全原本のGitHub公開と区別。次：許容Hと集合的F制約をX無界又は巨大単一素因数の排除につなぐ。


<!-- erdos1052-two-level-cap-20261202 -->
## 直接上界方向：二進源と素数源の直下一段による条件付き上界（2026-12-02）

開始索引8081242b52c9be73944b47410aaa35d8b4eaee7e、台帳327564692a6362b4b2fc722f60eeed818b2122af、親blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8、原H2型b4cacd7f1dd8fc29de375938c713eb77fdb3a623照合。上流#42923 merged。手動成果・先行signed primitive half/transfer-prefixの適用条件を再取得。

M: 原H2、3≤H≤2^21、L=floor((H−1)/2)。R_H(z) は z の2,5以外のH超素因数の種類数。追加条件 C_H: R_H(2^a+1)≤1、かつ2^a+1自体が5超の素数ならR_H(2^a+2)≤1。任意のX,e,L(P),K(P)について、C_Hの下でa≤max(10,L²+1)。奇数aはa≤L²、a≡2 mod4はa≤max(10,L)、4|aはa≤L²+1。円分packetの普通素因数は一意供給により正確な位数2bd。奇数源（親p+1の奇数部分も可）では3供給一意性、prime packetのh=2,t=0矛盾から各指数素因数q≤L、最大真約数d≤L、m≤L²。a≡2 mod4は既存符号付き原始半因子定理を利用。4|aなら親の除外によりb≥2^20、u>1は2大根、u=1はFermat素数源しか残らず、そのp+1=2(2^(a−1)+1)に奇数源補題を適用して上界。巨大Fermat数の合成数性は仮定しない。C_Hそのものは未証明。H>2^21の小b・巨大奇素数uは別残余。

C: H=91,L=45でa≤2026。4|aはb≥2^20に矛盾。奇数aの全13指数素因数を厳密試し割り証明書で排除、a=1も比で矛盾。a≡2 mod4はa≤45、全11指数の完全二進閉包を試し割り、6衝突、5生存の(a,X)=(2,1),(6,1),(10,2),(18,3),(22,4)。既存transfer-prefix X≥16と結合しC_91全域を排除。DFS/BFSの11行一致、再実行バイト一致。既存証明自体は今回は再実行せず。Lean/lakeなし、算術候補2未コンパイル、K増分0。原H2は未証明。条件付き上界、無条件上界ではない。公式担当・提出・beat/note変更なし。研究自動タスクをユーザー指摘に沿って上界優先に更新、周期・既存制約維持。

- [数学報告（公開要約）](erdos1052-research/reports/two_level_cap_20261202/README.md) commit f184cc35f3e6a4b463fa5d3bda09f9dd1630a80a, readback blob c9ccaa3c6479ce9e84bf15d43a0eee76afc3e664。
- [厳密計算コード](erdos1052-research/reports/two_level_cap_20261202/audit.py) commit 6889d8e712c26c3477192813bd41a1b3ecaab68f, blob 6ea22bfa25ee43d2ca91a9478b7044af8c01477d（実行原本一致）。python audit.py > verification.json。
- [検証要約・原本SHA256](erdos1052-research/reports/two_level_cap_20261202/verification_summary.json) commit 8ac6fe59989755fde41238fe9d8b86e846103e75。詳細JSON・Lean候補・全原本はローカル保全、全原本公開とは区別。
- 次はC_Hの一様成立を証明するか、二個以上の巨大根/子を持つ相補分岐から直接矛盾を導く。単独下界の引上げは原則停止。既存条件付き結果を完全H2として報告しない。


<!-- erdos1052-source-height-20261202 -->
### 2026-12-02 JST — Direct root/child height bounds and parity-branch audit (M/C/P/O)

- Scope: original H2 unchanged, exact balance and unique ordinary-prime supply from K04–K06, and existing K13 used. Start index blob `b4ffef7f584016d32190b35946d7062ba1c24249`, ledger `9eec1d08a220fd25302fffa4bcc247f48625168e`; parent source blob `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`, integrated target blob `b4cacd7f1dd8fc29de375938c713eb77fdb3a623`.
- M (paper, Matveev input): let (r) be the binary source ordinary-root count, (p_i+1=2^{h_i}5^{t_i}d_i), (D=\prod d_i) direct child product. For (r\ge1), (a<10(1+2r+\log D)[2^{42}(1+\operatorname{bitlength}(a))]^r). Thus fixed (r\le R), (\log D\le C a^\theta), (0\le\theta<1) give an effective upper bound without fixed X,e,leaf count,depth. For (4\mid a), all roots are nonleaves by quadratic reciprocity/LTE and (D\ge(r+1)!). Consequently (4\mid a, D\le a^\theta) gives an explicit uniform cap with no separate root-count cap. Neither extra hypothesis has been proved for all H2.
- M (elementary companion): five source (5^e+1=2\prod p_i), (r_5) roots, (D_5=\prod d_i) direct-child product, yields (e<2^{r_5}(1+r_5+\sum h_i+\log D_5)); for even e, all (h_i=1). Ordered (t_i) give nonzero congruence divisibility and quadratic prefix recurrence. Bounding e does not itself bound a.
- M/C recheck: Graham-type envelope (U_2=1.986946809983988\ldots<R(8,41)), parentless 3, no exceptional mod-3 prime, fixed source (13\to7). Combining prior exclusions and order constraints shows (e\equiv2\pmod4\implies a\equiv2\pmod4). This is a consolidation/recheck, not a claimed new general parity theorem. For (e\equiv4\pmod8), a 33-prime relaxed forest with true-designated fixed component (313\to157\to79) has product >2: this falsifies a strict <2 envelope on the relaxed class only; not a solution or counterexample to H2.
- C: 32 binary sources/74 prefix stages; 18 five sources/49 stages; 1000 synthetic products/4506 stages; direct leaf checks t=1..18. Independent exact SPF/packing DP (8192 states in each branch) agrees with independent geometric tail evaluation. Local RUN.sh: ALL_SOURCE_HEIGHT_CERTIFICATES_REPRODUCED. P: one uncompiled Lean candidate, zero new kernel-accepted declarations, no axiom audit. Existing declaration counts not increased.
- Published [report](erdos1052-research/reports/source_height_20261202/README.md) commit `694d844e19bd9e128d31efe769d597b5fe6fc02a`, blob `d668e50bd50f86d9516dbfb80418273e21e12434` (condensed, not byte-identical local README). [audit.py](erdos1052-research/reports/source_height_20261202/audit.py) commit `0d822e84c33d4aaa5a63401448b28ff11f87a91d`, blob `8394239756b9e83cf26797568f51144484633548`; [verify_envelope.py](erdos1052-research/reports/source_height_20261202/verify_envelope.py) commit `ac703630651aa75415673eee378739bb6e23ab54`, blob `b938b0dd9f25bdeededd9819540e04b5e7bacab6`; both exact local blob matches. [verification summary](erdos1052-research/reports/source_height_20261202/verification_summary.json) commit `80ae2f2cd701ba7612f350fb18fdf15a8a142653`, blob `72b38a0ac3f6b6487be413b0dcc73c7e184bec26`. All four read back. Reproduction: python audit.py > verification.json; python verify_envelope.py. Full local proof/logs/Lean candidate remain in local archive; not claimed published in full.
- O: no unconditional bound, no official proof. Priority: constrain root count and child-product growth jointly from the exact two sources, or contradict complementary unbounded sequences. No further lower-bound-only campaign. No assignment, lease, beat/note, or official submission change.


<!-- packet-child-cap-20261202 -->
## 2026-12-02 — Elementary prime-power packet/direct-child cap (M/C/P/O)

- Report: [packet_child_cap_20261202](erdos1052-research/reports/packet_child_cap_20261202/README.md), commit `cec2bd15d334df7cc7d77846c03ef9f6b029891f`, readback blob `034ff10411a2e33ac8c48ddfac8a477186456c4b`.
- Exact H2 unique ordinary-prime supply inputs retained. For a=b*u, b=2^v2(a), u odd, choose one minimum-five-valuation root from each maximal odd prime-power packet; use the nonfive signed half for b=2; also select a base root for b>=4. D_* is the product of selected ordinary direct-child products and divides D. Every odd packet has a nontrivial child product d; Q<(25/2)d if a odd, Q<(25/4)d if a even. Consequently a<=2*K^omega(u)*D_* with K=13 or 7. Distinct children absorb K^omega(u) to give a<=2*C(K,eps)*D_*^(1+eps) for every eps>0, with explicit finite C. No independent root-count cap, Matveev, e cap or X cap. Thus any sublinear D_*<=C0*a^theta, theta<1, gives a computable a cap in all parities. Stronger exact exclusion: D_*^2<=a has no H2 solution, by the uniform local inequalities and 34 exhaustive small-d congruences.
- Exact independent regression: 8428 modular valuation cases, 788 integer packets, 420 signed transports, 7881 synthetic divisibility cases, 35 source-only rows, 32 selected odd prime-power rows; independent modular/source checks and 34 small-case congruences. Both local Python audits reproduced byte-identically. Arithmetic Lean candidate uncompiled, zero kernel-accepted declarations added. Tests do not constitute an H2 proof.
- O: no uniform bound on D_* from the coupled equations and no exclusion of the supercritical divergent branch. Original H2 open; no change of assignment or official submission. Local full verification archive: erdos1052_packet_child_cap_20261202.zip (not assumed published here).


<!-- high-dyadic-two-source-prefix-20261202 -->
## 2026-12-02 — High-dyadic two-source prefix certificate and limitation (M/C/O)

- Start index f0a47c56838072f5e4552ef33503f91536e0be74, ledger 7477664aa70abdfff37ce11a13574570265abe82, previous packet-child report 034ff10411a2e33ac8c48ddfac8a477186456c4b. Pinned parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. Exact supply K05/K06 and existing parity exclusions reused, no K increment. Original H2 remains open.
- [Full report, scripts and exact logs](erdos1052-research/reports/high_dyadic_two_source_prefix_20261202/README.md), fixed source bundle commit d6763ef3f64387304d770ce504c3e453d4ebc7b0. All nine published file blobs independently fetched and matched local originals: README de57181c5be94db354286d6d7e936d3fb4fc1d8e, refine.py 342defec0fe9c8bf744e18036214dd3dd881159d, verify.py 69ec2f882b4ee42375a900d1934e9c88c1a4ac99, verification.json 300dfa34aa8a247c45ce8aa880d91cd08bd59aea, independent_verification.json 87bf0feed14adb718b06415f2ba66940fc5745b9, run.log d91984ab0c1428585386a2e029f7ad557f18c4f5, RUN.sh 8c21a714fc851d6d4f2791a8efe8ddcd62301319, explore.py d3d0db2e761020bf12bdb168ce86311aca15af4c, SHA256SUMS e336d5c21143c35b1b2c421423c1a6f9b5947d99.
- M/C: entire branch 4|a, e=4u with u odd. H2 forces v2(a)>=20, so binary ordinary roots >=2^21+1. Unique exceptional beta=2 mod3 is a true binary root. Remove beta, fix 3 and the complete five source 313->157->79. For B=10000 use all admissible descendant closures, C=200000 for least possible high direct parents, M=10^10 for exact prime smooth-leaf test. Rigorous upper bound F(P)<=K F_B prod W(p)/(1-S), K=(2^21+2)/(2^21+1), S=4561814854302031/9437184000000000000. Target 2-2^-90<F(P)<2; no bound on large primes or exponents imposed. 110481408 packings; 110479693 below target, 48 overshoot, 1667 survivors; 5894 forward and 77735 reverse visited nodes. For 97 order groups ord_p(5)=8m, only m=1,9,213,249 survive mandatory-root tests; last three are incompatible with H2's d=12 exclusion. Therefore if 4|a then the only ordinary root <=10000 of 5^e+1 is 313. This is a full-range exclusion conditional on a small nonbase root, not a uniform bound on a.
- M/C negative diagnostic: explicit 28-prime prefix with local sources 2^a+1 and 5^e+1 correctly marked for a=2^k,k>=33 and e=4q, q prime >18013. Two-source relaxed transfer interval contains a nonempty open interval near (1.955304373602472,1.95625). Exact witness X=2224,Y=5163; density of {X log2 5} gives arbitrarily large X,a,e passing these particular necessary conditions. Full high parent assignments and exact source products omitted. This is NOT a solution or a counterexample to finiteness, but explains why another cutoff or isolated lower bound is not enough. Larger B=100000 trial terminated status 9 and is excluded from certificate. Two independent exact Python implementations and rerun passed ALL_HIGH_DYADIC_PREFIX_CERTIFICATES_REPRODUCED. Lean/lake unavailable; no new Lean acceptance or axiom audit. No official submission, lease, or target change. Next: full source product equalities and jointly compatible high parents/leaves; no lower-bound-only extension.


<!-- root-core-packet-cap-20261202 -->
## 2026-12-02 — Coupled root cores and leaf-order packet cap (M/C/P/O)

- [Proof, assumptions, and residuals](erdos1052-research/reports/root_core_packet_cap_20261202/README.md), commit `1c5052b96641fcd3ac5a7222c1139ce6934640e8`, readback blob `5b759718b9c1e58cbdecfe99f2e285e7b8377992`. Start index f0a47c56838072f5e4552ef33503f91536e0be74, ledger 7477664aa70abdfff37ce11a13574570265abe82, previous packet-child report 034ff10411a2e33ac8c48ddfac8a477186456c4b. Parent and exact target rechecked; #42923 merged, #169273 open/unmerged.
- M1: For exact H2 ordinary-prime supply, write p+1=2^h5^t d, leaf iff d=1. B2=5^v5(source)*product of nonleaf binary roots; M5=product of mixed (t>0) five-source leaf roots; C5=all remaining five-source ordinary roots. These are root products, not the earlier direct-child products. Mixed five-source leaf has h=1,t even by quadratic reciprocity and mod3; 2=5^(-t) mod p implies 2^e=1. Therefore M5|gcd(5^e+1,2^e-1), (5/2)^e<2*C5. Binary roots have h<=2 (h=1 if even a), leaf H<=2T+2 or H<=T/2 if even a, T<=X. Hence 2^a<B2*2^(5X+2), and 2^a<B2*2^(3X) if even a. Combining X<=e gives **2^a<2^7 B2 C5^5**, and **2^a<2^3 B2 C5^3** if even a. For fixed C>=0,theta<1, log2(B2 C5^5)<=C a^theta implies uniform a<(2C)^(1/(1-theta)) using a>=14. No X or root count assumption. For bounded X, log2 B2<=C a^theta alone suffices.
- M/C2: Two entire additional classes are empty: B2 C5^5<=a^32; or even a and B2 C5^3<=a^21. e>=41 gives C5>5^41/2^42. Six exact integer comparisons force a>=318 or 194 and inductively contradict the respective coupled inequalities for all such a. No assumed finite cutoff.
- M3: BCZ 2003 (DOI 10.1007/S00209-002-0449-Z) yields log M5=o(e), log C5/e->log5 uniformly as e->infinity. Fixed fractional height deficit log C5<=(log5-delta)e gives e and X bounded (ineffective BCZ threshold), so binary sublinear log height yields a bounded. Elementary effective deficit log2 C5<=(log2(5/2)-delta)e gives e<1/delta. Neither deficit established for all H2.
- M4: a=b*u, Q=q^j||u, N=bQ,m=N/q,G=(2^N+1)/(2^m+1), B_Q=5^v5(G)*product(nonleaf ordinary roots of G), beta=bitlength B_Q. Every ordinary root exact order 2N. mu=min t>=1 with Q|2^(h-1)5^t-1 for h=1,2 (b=1), h=1 otherwise; mu=infinity if q=5. For b>=2,q!=5 mu=ord_Q(5). Distinct leaf (h,t) imply loss 1-P<=5^(-mu), P>1/2, independent of root count. Matveev on the direct normalized packet and on the product retaining 2^m+1 gives min(m,mu)<2^42(1+bitlength(2N))(1+beta) and min(N,mu)<2^42(1+bitlength(2N))(beta+m+2). With beta<=C Q^theta and mu>=c Q^delta, 0<=theta<delta<=1/2, b<=2, Q^(delta-theta)<K(4+log2 Q), K=2^42(C+4)/c; explicit Q<2^E and lcm cap on a. For b>=4 no binary root leaves, beta>=Q, adding base-height b+1<=C b^theta bounds b. Bounded X<=X0 needs no mu hypothesis: (2/3)Q-1<C Q^theta+5X0 bounds each Q. For b=2 order lifting automatically supplies mu>=cQ^delta for fixed finite prime set, or j>=2 non-Wieferich q (mu>=sqrt Q), with q=5 automatic. Odd a discrete-log residual separate. These are conditional upper bounds, not a proof of the uniform conditions.
- C: both independent Python outputs reproduced byte-identically. 22 packets, 3 duplicate-source rejects, 33 root-order certificates, 60 mixed shapes, 16 five sources, 198 lift checks, 21120/30720 exact gap checks, four binary modular controls, two five-source leaf controls. Six polynomial comparisons checked by all three audits. [Executed BigInt audit](erdos1052-research/reports/root_core_packet_cap_20261202/reproduce.js) commit 002d494e0e2ff45ff2a6ca79c534fc972bf83f88, blob 3199c41861f94264a71973d92f9592777da308af (identical readback); [verification summary](erdos1052-research/reports/root_core_packet_cap_20261202/verification_summary.json) commit 9891963716bcbb1b56ebb5b6fa33dbb8d23f09b8, blob 245349fbc3ddbda5d9f8796a47b64a9a51e812ea. Reproduce with node reproduce.js. Full local original proof, Python scripts, logs, hashes, three uncompiled arithmetic Lean candidates are preserved in local archive. The public report is condensed, not the entire archive. No kernel acceptance or axiom audit added; Matveev/BCZ external paper inputs only.
- O: bounded X residual has unbounded binary core heights; unbounded X residual large root-core heights and/or low-order packets. No uniform control of these quantities from exact balance proved, so original H2 and R2 children remain open. No assignment, lease, beat/note or official submission changes. Next: use the exact source equations and ordinary child uniqueness to control the large-core regime, not merely raise lower bounds.


<!-- erdos1052-group-no-carry-20261202-recovery -->
## 先行 group-no-carry の照合（2026-12-02）

前回未反映の erdos1052_group_no_carry_20261202.zip の SHA256SUMS を全件照合し、READMEと台帳差分を確認。既存のC件数を今回の新規計算と数えない。元(E)、X,Y、Z=Y+1、R2(X)は底2で5の指数の正分割、R5(Z)は底5で2の指数の正分割で、床和に繰上げのない最大部分数。a=b*u,u=g*v,gcd(g,v)=1,g>1,b=2^v2(a)のgroup identityからτ(v)>R2(X)⇒bg≤Y。五進側e=b5*u5,u5=g*vではτ(v)>R5(Z)⇒b5g≤X。a=2sの符号付きbase halfを使えばτ(v)≥R2(X)⇒g≤2Y+1。いずれも条件付き。前回のX17例は公開discrete_transfer_prefix報告によるX17,18全排除・X19下方記録排除で既に不要。今回新しい約数鎖定理はcoprime条件なしで重複素因数も制御する。前回の原本ZIPはローカル保全、全ファイルの公開を主張しない。


<!-- erdos1052-divisor-chain-cap-20261202 -->
## 自動研究：符号付き約数鎖による重複込み指数上界と合成s分岐の完全排除（2026-12-02）

開始台帳7477664aa70abdfff37ce11a13574570265abe82、索引f0a47c56838072f5e4552ef33503f91536e0be74、統合target b4cacd7f1dd8fc29de375938c713eb77fdb3a623、UnaryArithmetic cd9a2c6d7deea2813e68b4f448edbfcddf981b19、verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b取得。親#42923 merged、#169273 open/unmerged。先行discrete_transfer_prefix README blob 6726b18b774e28d05c9b7ca95770c9b64de0f6feから既存X>=20を使用、同先行計算の再実行・新規加算なし。途中別研究が台帳を更新したためcreate_file初回409、最新読取り後に研究報告の作成成功。既存記録は保持。

**M**：正a,eの元(E)、一意供給完全二源森、a=2s,s奇数、X=v5(2^a+1)+Σ_D2 t,Y=Σ_D5 h=floor(log₂(5^X)),T=5^X/2^Y∈(1,2)、R=R2(X)を無繰上げ正分割の最大長とする。A_r^η=2^r+η2^((r+1)/2)+1、χ(k)=(-1)^((k²−1)/8)。符号付き整除A_r^η|A_(rk)^(ηχ(k))（奇数r,k）の既知輸送を、互いに素でない任意の約数鎖r0|...|r_l=sに適用。r0≥2Y+3のとき、基底二半因子と各段二商B=A_(rk)^(ηχ(k))/A_r^ηの積が源全体、普通素数森の互いに素性から予算分割Wの総和X。規格化はbaseでd=r0、商でd=r(k−1)。x=2^(-(r−1)/2),y=2^(-(rk−1)/2)≤x³/2,δ=2^(-Y-1),x≤δ。商比(1+ηχ(k)y+y²/2)/(1+ηx+x²/2)は厳密に(1−δ,1/(1−δ))、η=-1で>1。整数2^z5^Wの1下方gap≥δとT≤2(1−δ)から全U=2^(H−d)5^W∈[1,2)、正Wは同時無繰上げ分割。基底plusはW>0、minusでW=0なら既存no_unary_uncharged_halfで2葉以上、各純葉h>(r0−1)/2、H≥r0+1>H=r0矛盾。各商対は少なくとも一つ正W。従って **r0≥2Y+3 ⇒ R≥l+2**。K=Ω(s)≥RならR−1個の最小素因数（重複込み）を除いたr0に適用し、r0≤2Y+1,s≤(2Y+1)^[K/(K−R+1)]≤(2Y+1)^R、**a≤2(2Y+1)^R**。R=2なら全真約数≤2Y+1、合成sに対するa上界。負規格化商がW=0ならF∈(1/(1−2x/3),1/(1−x))、純Mersenne葉h>m=(r−1)/2、経路積上界によりh=m+1の葉必須、m偶数かつ(r+1)/2素数。主capに不要な補助結果。両e奇偶、葉数・深さ・根数上界なし。X/Rの絶対上界は未証明。

**M/C（全e奇偶）**：q≤149の奇素数で3,5,11以外の全31種はsの素因数として不可。q≠5の2^(2q)+1は源v5=1、3無し、普通根積1 mod3なので1個の2 mod3根があれば2個以上→3二重供給。19は229,457の根と229|458、53,89,113,137,149は普通平方供給、83は13063537→6531769→4057→2029から7の二重供給。混合対15,33,55は13,41,2113から7再供給、25は41,101から3、27は13と279073→139537から7、121は91961+1が9の倍数。すべて明示整除・試し割りで照合（既知排除も含む）。素因数が3,5,11のみならs∈{1,3,5,9,11}、全X≤4で先行X≥20と矛盾。**R2(X)=2,Y≤74 ⇒ sは151以上の素数**。X=20ならY=46,R=2、合成sのa≤17298を構成した上で全分岐を排除、任意の巨大q^2も含む。一般X≥20や巨大単一素数sは未解決。

**M/C（固定Xの仮定を外した分岐）**：R2(X)≤R0,T>c>1、wをnorm(w)^R0≤cなる正整数とすれば、X>R0*wはwをR0回と残余の無繰上げ分割で矛盾、X≤R0*w。3,5,11のいずれかがsを割れば固定subsourceのF>=min(16/13,64/41,1024000/838861)=c。R=2,w=19でnorm(19)^2<c、X≤38。独立二DPでR=2かつT>cのX最大32,Y≤74、上のs素数≥151と矛盾。従って **原H2、a=2s、R2(X)=2 ⇒ gcd(s,165)=1**。X固定不要、両e奇偶。条件R=2のまま一般Xとsの絶対上界はO。

**C**：780符号付き商、380純商leaf比較、5150整数spacing、X≤100床和DPの二実装一致、31全奇偶素因数証明書、6合成約数衝突、4完全小二進森。audit.py二回JSON完全一致、bash RUN.sh => ALL_DIVISOR_CHAIN_CAP_CERTIFICATES_REPRODUCED。SymPyは候補発見のみ、最終確認は標準ライブラリ厳密試し割り・整数剰余・Fraction。有限回帰は一般定理の証明とは区別。Lean/lakeなし、K増分0、公理監査なし。公式提出・担当・lease・beat/note変更なし。

- [証明報告](erdos1052-research/reports/divisor_chain_cap_20261202/README.md) commit fc2ebaf9d3cedcfd7bcc3ea98fce694d4a207508、読戻しblob d51693c26f121215a68758c04259375d4ba98361（ローカル完全版の要約）。
- [実行コード](erdos1052-research/reports/divisor_chain_cap_20261202/audit.py) commit 97626b0e57f769586ee1a9babbe9b907db8c8f71、blob 43d4da6ccadfedbadba627c40b1476bc6eb112c0、SHA256 7cad0c27de89070d11d8476cc8ccf87cda591a9d31079c02046d50b645277819。
- [実行結果](erdos1052-research/reports/divisor_chain_cap_20261202/verification.json) commit 3333f762e92fa4a7530c33ee6955bb32f0f70633、blob 1e74680c1d86b998314f5a3442d554b02f9017ef、SHA256 922b07a1939f196b4ec10c5d22179f852fc50341554a716776bd0a5958151ff3。両公開blobと実行版一致。python audit.py。
- 原本ZIP erdos1052_divisor_chain_cap_20261202.zip（全証明・コード・ログ・RUN.sh・SHA256SUMS・台帳差分）。原H2/R2両子O。次：巨大単一素因数の高域多経路の排除、及びR2とXが共に変動する場合の絶対上界。新規下界だけの研究は優先しない。


<!-- erdos1052-anchor103-cap-20261202 -->
## 自動研究：103の二進所属と無繰上げ最大長2の全域排除（2026-12-02）

開始台帳9fed01fa785c8e030f72ac0f86789bca13c47ea7、索引8981763f00646a8d0f063b1a77acaee6914574c2。統合2e097d213e8b7e4447bcde38f84bdfc2da48dc40のtarget b4cacd7f1dd8fc29de375938c713eb77fdb3a623、UnaryArithmetic cd9a2c6d7deea2813e68b4f448edbfcddf981b19、verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9bを読戻し。既存奇数eの103強制は4e083caのauto_integration_audit.md §6、blob 6f986825d8fb9010c25737aefcfdad93c008b667を再取得して利用。既存のGraham証明書そのものは再実行していない。原H2の型・担当変更なし。

**M/C（全正指数完全収支、両e奇偶）**：X=v5(2^a+1)+Σ_D2 t、Y=Σ_D5 h、l(w)=floor(log₂(5^w))、T(w)=5^w/2^l(w)、R=R2(X)を無繰上げ正分割最大長。完全収支でT(X)=(1+2^-a)F2、2/T(X)=(1+5^-e)F5、1<T<2。R=2ならT≤25/16（X>2,T>25/16なら1,1,X−2で三分割）。103∈D2は7,13,103の完全閉包A=128/103を強制。3∈D2ならT>(4/3)A>25/16、矛盾。従って3-free D2、奇数aまたは4|aなら二進源から3強制のためa=4m+2。全p∈D2は1 mod3でh+t奇数。T(19)^2<A<TからX>38なら19,19,X−38の三分割矛盾、X≤38を導出（仮定しない）。

m≥10と仮定。半因子A±=2^s±2^(m+1)+1,s=2m+1、正規化R±=1±x+x²/2,x=2^-m≤ε=1/1024。W±=v5(A±)+各森Σt、H±=Σh、U±=R±F±=2^(H±−s)5^W±、積T(X)。U>1−ε、0≤W≤38で1直下の格子gap min(1−T(W)/2)=65753609792252635571/4722366482869645213696>ε、U≥1。U<T/(1−ε)≤1600/1023<2。plus W=0は不可、minus W=0ならU=1,H=s、5-free半因子の既存no_unary_uncharged_halfから2葉以上、各純Mersenne葉h>mなのでH≥2m+2>sと矛盾。両W正、U=T(W)、無繰上げ分割。今回この部分はMatveevなし。X≤38,R=2,T>Aの全10候補2,5,8,11,14,17,20,23,26,29と全正分割を整数DP・整数分割全列挙で照合。103を含む半因子のF≥Aを可能にする予算はW=1だけ。必要F∈[2621440/2099201,1280/1023]。

W=1なら混合頂点は高々一つでt=1。19,31,79,127が同半因子にあればF>上端。上向き経路分割で7→13→103の次親は、純一子h=1で205合成、h≥3で≥823、分岐または混合h偶数≥2も≥823。従って経路積≤A*(824/822)。他の純Mersenne葉h奇数≥13の全寄与≤3072/3071、唯一あり得る混合葉はh偶数≥8,p≥1279（19,79不可,319合成）で経路積≤1280/1278。よって任意頂点数でF≤335544320/268844553<2621440/2099201、矛盾。m≥10排除、**a≤38**。この後だけ小a=2,6,10,14,18,22,26,30,34,38を完全試し割り閉包：5 valid a=2,6,10,18,22は103無し、他5は二重供給。従って **正指数完全収支で R2(X)=2 ⇒ 103∉D2**、全a/e奇偶、固定X・葉数・根数・頂点数・指数下界不要。原H2の全称a上界とは区別する。

**H2への帰結**：既存の奇数eの103強制と3∈D5から、R=2なら103∈D5、T(X)<309/256。X=20は奇数eの全分岐で排除（R2(20)=2）。既存X≥20の下で奇数e,R=2はX≥35。別に3∈D2,R=2ならT>4/3、同じ19の議論でX≤38、DPでX=20のみ。先行e=2 mod4,X20排除と併合すればX20はe=4 mod8の枝に限定。ただしR=2以外のXは別。巨大単一素数s、X≥35,R=2、R無界の枝と原H2はO。

**C**：実行audit.pyを2回実行しbyte一致。146784個の非減少整数分割(1≤X≤38)とDPの独立照合、10小指数の完全試し割りとDFS/BFS一致、厳密Fraction比較。新しい全称部分は上記数学的証明であり数値検査から外挿しない。Lean/lakeが現環境にないため新規形式証明K=0、公理監査なし。既存の形式受理補題を引用、Graham強制は紙上/計算既存入力。公式提出・lease・beat/note・担当変更なし。

- [公開証明](erdos1052-research/reports/anchor103_cap_20261202/README.md) commit 03a012d0a170ca4ec2beeabaaeffc7c73068e9a1、readback blob 7f9c3826aaa946f9b9e11df4fc92b7e103d44614（ローカル全文の要約）。
- [実行コード](erdos1052-research/reports/anchor103_cap_20261202/audit.py) commit d98886039bed8113a4396e091989bf1360c19d46、blob 6b89d32f9bee55a1e6ad2a8a50a535d496e4d12b 実行原本一致、SHA256 c6af4d3f9b232730ef8d8fcb11f16d3620c831fc80d26b5a6956a5c9bfe349a0。python audit.py > verification.json。
- [検証要約](erdos1052-research/reports/anchor103_cap_20261202/verification_summary.json) commit 1ab436f0057be863441cac7bd27627c281f8d053。ローカル完全JSON SHA256 d659bf56e4f1947fd0a4e7373297ea34d9df5245ddc0b1d24aab909fa5887d53、blob 1a2ecf966e50d0af659e556570d06e6cb21d9f57。要約と原本を区別。
- 次：X20残余e=4 mod8を二源の完全性で排除するか、R=2,T→1,F5→2の発散枝を源供給から排除。既に閉じた枝を再検査して新成果に数えない。無条件絶対上界は未証明。


<!-- charged-prefix-20261202 -->
## 2026-12-02 — Charged-prefix five-exponent cap and multi-ray obstruction (M/C/P/O)

- Start index 8981763f00646a8d0f063b1a77acaee6914574c2 and ledger 9fed01fa785c8e030f72ac0f86789bca13c47ea7, pinned upstream parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and exact H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623 retrieved. Prior discrete-transfer and single-ray proofs read and not recounted.
- [Proof](erdos1052-research/reports/charged_prefix_20261202/README.md), commit c21651ee0bb3f241a7e05a47545903d447180111, readback blob 57e07c409a99df279b1c9e5304b32bc5b74e196d. M1: for exact H2 complete D5, X>=1, Y=floor(log2(5^X)), m5=#positive t=v5(p+1) vertices. An increasing prefix with H=sum h, W=sum t, root product R and F=2^H5^W/R has T/F-1>=5^(-z), T=2^(Y+1)/5^X,z=X+W. When positive t remains, exact correction 1+5^-e and geometric tail give next p+1<=2(Y-H)5^z, t<=z+floor(log5(Y-H)). Thus e<=2^m5 X+sum_(i=1)^m5 2^(m5-i)floor(log5(Y-i+1))<=2^m5 X+(2^m5-1)floor(log5 Y)<=5^X(X+floor(log5(3X))). All X/parities; if e/X diverges then m5 diverges. Sharper elementary fixed-X e cap, not a new proof of fixed-X finiteness. X/m5 not bounded, no absolute a bound.
- M2: exact disjoint odd-integer affine two-ray relaxed model with X=20,Y=46, target T=5^20/2^46. S=sqrt(2)/2, U=31-(256/T)/(7-S) are irrational in (0,1). Binary one positions yield increasing disjoint rays from 7,31 with individual limits 8/(7-S),32/(31-U), irrational, product T rational. Composite 51 and 121 explicitly present; no prime closure, exact source or transfer identities claimed. This only disproves inference from individual irrationality and disjoint affine labels to irrational product; does not refute H2 or the single-prime-ray theorem.
- C: [audit.py](erdos1052-research/reports/charged_prefix_20261202/audit.py) commit 1e8f1667e43bb891b48175e4c89a6b4e4965600d, blob c2098cfee431d52d6a5ca2ab27a45b9f08782bcb; [multiray.py](erdos1052-research/reports/charged_prefix_20261202/multiray.py) commit 370e521d58dcb1b8b69b9998bccd4a548c2c95a9, blob d23a8c00328e40606aa44797acdb09748178e825; both exact executed local blob matches. [verification.json](erdos1052-research/reports/charged_prefix_20261202/verification.json) commit 6ab1114939f20ce07733b2e79bf5bb50d1424f32 blob e61eb59dde3d966b2b90e15534509f38671ee687; [multiray.json](erdos1052-research/reports/charged_prefix_20261202/multiray.json) commit 307bf01484d943706155c013c353540b1acaa7c7 blob c8b32b7f79bc7cc619378cfbe88bcf13bcf46ca4. Reproduction: python audit.py; python multiray.py. Both rerun locally byte-identically, 2100 target gaps, 960 tails, 10208 costs, 1540 recurrence controls, 3 known small five-source forests outside H2; 192 binary digits per relaxed ray, 103/110 labels. Full local proof, logs, candidate Lean arithmetic lemma and hashes retained; published report condensed. Lean/lake absent, no new K or axiom audit.
- O: bounded X gives bounded e, multi-path/infinite-leaf binary divergence still open; unbounded X gives relative e cap only, e comparable to X and a diverging remains open. No progress percentage increased, no assignment/lease/beat/note/official submission changes. Next use actual prime/source equations to control both remaining regimes.


<!-- joint-parent-packing-20261202 -->
## 2026-12-02 — Recovered simultaneous parent packing and exceptional-root closure (M/C/P/O)

Prior run started index 3c724bba7eb2e0262dd8044ce8b2b9676664c503, ledger 14e7d829c00cbb7eaf5b1ec7ab0b99a2036772b1, parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. It proved the previously reported 1010 whole low-prefix exclusions from 1667 prior classes on 4|a, e=4 mod8, leaving 657 relaxed classes, by compatible parent packing with rigorous infinite tail and a finite beta cap. For the last extra exclusion beta<=106119282, the entire 18-case order-filtered interval was checked. The two prime cases fail the required two-part of ord_beta(2). Prior two independent exact audits agreed; ALL_JOINT_PARENT_CERTIFICATES_REPRODUCED. No K increment. The strict relaxed T_X interval witness is not a genuine solution or an unboundedness proof. These are previous results, not newly counted here.

Recovered the exact prior [README](erdos1052-research/reports/joint_parent_packing_20261202/README.md) at commit 182e759b1339dbc06e60ae86027dab040b2f12c2, readback blob da34b4f4e45729fbfee0528e3d39eb5f95bee032 matches original. Prior full ZIP retained locally (SHA256 6292073dd25e189fa393a12154a842fafc2a0b0ba9b4dce188399a04eca02b77); publication of all its original code/raw logs remains unconfirmed. Prior timeout/429 no longer prevents access to the proof report, but this is not full bundle recovery.


<!-- pure-tree-cap-20261202 -->
## 2026-12-02 — Finite pure-five-tree closure and exact source-product caps (M/C/O)

Start index 8981763f00646a8d0f063b1a77acaee6914574c2, ledger 9fed01fa785c8e030f72ac0f86789bca13c47ea7; concurrent anchor103 and charged-prefix updates preserved. Parent blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8, integrated exact H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623. No change to original target, assignment, or official submission.

M: exact positive balance, e=4u with u odd and 3 absent from D5 (in particular 4|a). The fixed component 313->157->79 is forced by 626|5^e+1. D5' is the complement of this fixed component within D5. Assume every vertex in D5' has t=v5(p+1)=0 (equivalently X=e-1). All ordinary labels are 1 mod3, not 0 or 4 mod5, not among 3,79,157,313, and each h=v2(p+1) is odd. Exact nonbase root product Q=(5^e+1)/626. True roots satisfy p=1 mod8 and v2(ord_p(5))=3. A pure unary source component has root h=1, its child is 1 mod4 and also has h=1; root residue 2 mod5 forces child 4, and root residue 3 forces grandchild 4, impossible. Thus root=1 mod5. Descending pure unary vertices force h=1 mod4, child=1 mod5, and the leaf likewise. In particular leaf 524287=2^19-1 cannot occur in such a component with no h cutoff. This does not exclude mixed or branching completions of the prior relaxed witness.

M/C: construct finite closed supersets C(S) of possible root labels per disjoint leaf subset; include every leaf, every merge of smaller disjoint blocks, and every unary transition q->2^h*q-1 for the necessary alphabet. The independent verifier proves closure by checking every transition/merge and explicit rejection witness; induction over arbitrary finite actual trees proves coverage without a depth/vertex/root-count cutoff. Rejections only exact size/residue/fixed-label incompatibility, nontrivial divisor or explicit strong Miller-Rabin compositeness witness. Retained labels may be composite, safe for the upper bound. Apply exact order condition at true roots, then maximize products over disjoint leaf sets. Case A (all D5' h<=11, arbitrary branching): 4631 states, 56701 rejection witnesses, 61326 closure checks, Pmax=7938783664608283349041, Q(36)>Pmax, e<=28. Case B (all D5' h<=193, unary): 691 states, 33217 rejection witnesses, 33859 closure checks; all root-candidate sets empty, Q<=1, e<=4. Both contradict e>=41 and close entire stated structural classes independent of a,X,depth and exponent-search range. These additional structural assumptions are not proved universally.

C: generator and independent verifier run and rerun byte-identically, ALL_PURE_TREE_UPPER_BOUND_CERTIFICATES_REPRODUCED. [Report and scripts](erdos1052-research/reports/pure_tree_cap_20261202/README.md), fixed complete public reproducibility bundle commit 21b115bbf91ae50d51e22ca3e6991b390a0cb395. Readbacks all exact: README 4a05d7f056d4377c27312e4773d3aafd8aa6357b, audit.py 35106d736bfc3c08a77ce0cba7b90be381eabe57, verify.py 2458f8b0db538a1b1e21fa70152d6d6804dc5266, verification.json efac7fb058c8e48c2c9dd80032e5a1e32fc4e62e, independent.json 2252911075e23b93b24f6302a17a3f0a5945dd65, RUN.sh d031f8b37686a1e5c9f784bf44d362aa43994348, SHA256SUMS 230ca05bbf40c8909d34632d22b1eaec60fd92d9. Raw certificate.json generated locally and preserved, SHA256 a38bc350c942d27b0076a7280f56f7ca39c355c7ba3f4008ef2f475e157f972a; reproducible from public generator, not claimed separately uploaded. Python 3.10+ standard library; bash RUN.sh. Lean/lake absent; no kernel acceptance or axiom audit, K increment 0. O: unrestricted h and arbitrary positive t or branching outside the proved classes; general H2 absolute upper bound still open. No numeric completion increase, no further lower-bound-only campaign. Next seek control of arbitrary mixed five-source trees and high binary source product, not just a larger H cutoff.
