# Erdős 1052 以外の数学成果：提出状態と回収一覧

2026-12-01 UTC。対象は、ユーザーの「以前のものも、未提出で提出価値があるものをすべて」という依頼に対する、Friedland / tensor rank とその他の数学枝の棚卸しである。原 Erdős 1052 H2 は [別一覧](ERDOS_SUBMISSION_INVENTORY.md) に分ける。

## 1. 今回確定したこと

1. 公開 fork のブランチを 3 ページ、**209 件**取得した。名前からの系列分けは、Friedland / tensor 133、原 Erdős 1052 系 59、その他の数学 9、portfolio 1、基点 main 1、リポジトリ機能 6 である。これは定理の件数ではない。全 209 件を [branch_family_inventory.json](../source/other_math/branch_family_inventory.json) に保存した。
2. **7×8×8 と 7×9×9 の完成 proof は既に上流 main にある。** 7×9×9 の四子 proof だけでなく、親 H1 を直接閉じる `OMA.solution` もある。古い proof 候補・分割・高速化実験を、その問題の未提出証明として再提出しない。
3. **Erdős 1140 の当人による還元 PR #20540 は既にマージ済み。** 小範囲 H2 と次の prime-values H1 の proof も現在の上流にある。Erdős 292 の三つの変種、正規数・類数問題の還元、Erdős 101 の短縮対象も上流に存在する。
4. 自 fork **PR #16 は open draft** で、base も自 fork である。上流 PR として数えない。七枚スライスの全 square family と残りを分ける還元で、種の証明とは別である。
5. 未提出の研究成果として、**任意の第一軸次元に一つの厳密 square seed を作る一般 grid 構成**、**m≡0,1 (mod k) の marked k-plane 構成**、**七枚スライスの有限体 base/border/cross 証明書**を実バイトで回収した。その後、13 本の関連 head の diagnostics 全 66 ファイルも Git blob 一致で回収し、一般 rectangular grid、下位 rank 帯、mixed pencils、有限 seed lift、手法の障害まで範囲を広げた。66 は延べ資料数であって、Erdős1052 の 66 Lean modules とは別である。さらに七枚系25 headの延べ472 source/workflow files（83種類のGit blob、診断sourceは47種類）と23本のCI生ログを回収し、12個のclosure入力へ対応させた。最後に、既知の残り5 headの21資料も完全回収し、8資料の先行コピーと13資料の新内容を区別した。紙上証明、有限検算、完成 Lean を混同しない。
6. `research/friedland-uniform-short-axis-increment-20261201` は、現在取得できた branch 一覧では基点 **`2c51b93c40315f0d44015065a3363a1ce9b3503f`** を指す。この commit は 11 月 28 日の別問題の既存 commit で、短軸増分の新結果ではない。**ブランチ名の存在だけで成果の push を主張しない。**
7. 正式還元候補の最終main照合は `e26322f602db05ee63eb5fc67dc7343af1391b23`。両候補の実祖先と検証規則の計17ファイルはビルド基点31c30caから不変で、七枚R1枠も空いている。[最終照合](../verification/FINAL_MAIN_COMPATIBILITY.json)。**F04の通常の完全checkerは実祖先・guard・提出main・公理監査まで成功し、exit0 / accepted。** [最終判定](../verification/friedland_integrated/attempt_02_warm/verdict.json)。初回の祖先exit1は原因未確定の履歴として保持し、同一ソース再実行と完全checkerの成功で現在状態を更新した。remote branch・上流PR・GitHub CIは未完了であり、歴史的finite/growth成功とも別の検証である。

全ブランチの頭部を把握した一方、133 本の tensor 研究枝の本文・全検証ログを今回すべて回収したわけではない。ただし、ここまでの実資料から具体的な定理・証明書として識別できた有価値の優先群は、最後の5 headまで回収して提出原稿の入口へ含めた。既知の結果本文の回収と、内容未特定の枝名の一般的な未監査を区別する。全枝の完全監査を主張しない。[既知成果の範囲確認](../verification/KNOWN_RESULTS_COVERAGE_REVIEW.json)。

## 2. 根拠となる固定点

| 記号 | 証拠 | この一覧での使い方 |
|---|---|---|
| O1 | 初回上流比較基点 `6e235ef60c6eda226038e53a43595abe1f8640d2`、[対象ファイル一覧](../source/current_upstream_target_files.json) | この固定点のmainで何が存在したか。source/other_math/upstreamに重要ファイルを実バイトで回収。 |
| O2 | [上流対象 manifest](../source/other_math/upstream_target_manifest.json)、[その他対象 presence](../source/other_math/other_upstream_presence.json) | Git blob、SHA256、実ファイルの存在確認。ブランチ名だけでは判定しない。 |
| O3 | [全 fork branches](../source/other_math/all_fork_branches.json)、[系列別一覧](../source/other_math/branch_family_inventory.json) | 209 件の名前と head SHA。成果の完成度は原稿・検証記録から別に判定。 |
| O4 | [fork PR #16](../source/github_readonly/fork_pr_16.json) | state=open、draft=true、merged_at=null、head `689daa75a39922e93d04f9fb0d29cf880744dbb6`、base は自 fork の `oma/Arxiv0805-square-parent-sync-20261129`。 |
| O5 | [上流 PR #20540](../source/github_readonly/upstream_pr_20540.json) | Erdős 1140 還元、head `35f584bd2250ae23cde4c80b94d248565aedf1a5`、2026-11-28 10:23:47 UTC に merged。 |
| O6 | [fork main の実 commit](../source/other_math/fork_main_git_commit.json) | `2c51b93c` は 2026-11-28 03:50:33 UTC の `CongruentNumber.Tunnell_even... (#8652)`。tree `9d34317a02b9c73464a9be55c8638b5b98b82acd`。新しい短軸増分の記録ではない。 |
| O7 | [eddfbcb commit](../source/other_math/friedland_even_cauchy_commit.json)、[diagnostics tree](../source/other_math/friedland_even_cauchy_diagnostics_tree_mcp.json)、[回収 manifest](../source/other_math/friedland_even_cauchy/MANIFEST.json) | all-d two-hyperplane grid increment。diagnostics 16 ファイルと検証 workflow 3 ファイルをすべて Git blob SHA1 一致で回収。[完全 manifest](../source/other_math/recovered_git/friedland_grid/MANIFEST.json)。 |
| O8 | [marked-residue commit](../source/other_math/friedland_mark_residue_commit.json)、[保存済み原稿群](../source/other_math/library_recovered/FRIEDLAND_MARK_RESIDUE.md) | commit `42c2dfcbd8e2c46994cea38e1d798b30fda65739` は `67c53c58...` の後継。主原稿・コード・結果は保存済みファイルから回収。 |
| O9 | [TensorSeven archive](../source/other_math/library_recovered/TensorSeven_GF2_GF3_GF5_Verified_blocks.zip) | 12 ファイル、ZIP SHA256 `5de58e78e7d02fd7a1f88ec94cf9f846a06e4d448bedcca52f8d9e1724f7b2ae`。README の限定を保つ。 |
| O10 | [最終main互換性](../verification/FINAL_MAIN_COMPATIBILITY.json) | `e26322f602db05ee63eb5fc67dc7343af1391b23`。正式2候補の17ファイル・target・空き枠を限定照合。133研究枝の全結論を再監査した記録ではない。 |
| O11 | [最後の5 head回収](../source/other_math/recovered_git/final_queue/RECOVERY_SUMMARY.json)、[重複照合](../source/other_math/recovered_git/final_queue/SOURCE_DEDUPLICATION.json) | 全21資料のGit blob一致。一般tail、modular bridge、零延長障害をF19〜F21へ、既存包含のfull-band構成をF22へ、d=5族をF01へ対応。 |

上流に proof ファイルが存在することは、新規提出を重複させないための直接の証拠になる。ただし、当人のどの fork commit が採用されたかは、PR metadata や本文一致を確認したものに限って述べる。例えば 7×9 の四子 proof は本文に **@kaceymon** のクレジットがあり、Erdős 1140 の後続二つの proof には **Frankie Wang** の著作権・ライセンス表記がある。全てを今回の本人の新成果と数えない。

## 3. 現在の上流で閉じている部分

### 3.1 Friedland の有限 tensor formats

長い共通接頭辞を

`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2`

とする。

| 対象 | 現在の上流ファイル | 読み取れた結論 | 今回の扱い |
|---|---|---|---|
| 7×8×8 | `proofs/<prefix>.R1.H1.lean`、64,282 bytes | 22 個の binary triples、448×506 tangent、mod 2 証明書から複素全射、元の有界 witness。 | 既提出側へ。旧 standalone や CI 試行を新しい解決として再提出しない。 |
| 7×9×9 全体 | `proofs/<prefix>.R2.H1.lean`、302,204 bytes | packed natural-number 証明書と `theorem OMA.solution : ...R2.H1`。 | **親 H1 を直接閉じる proof が既にある。** 古い「四子や五葉がまだ必要」を現在の未提出状態として繰り返さない。 |
| 7×9×9 の四子 | `proofs/<prefix>.R2.H1.R1.H1.lean` ～ `.H4.lean` | 四群の標準基底 witness。各ファイルに @kaceymon のクレジット。 | 四子も上流に存在。別々の未提出新結果とはしない。 |
| 7×8 / 7×9 を切り出す還元 | `reductions/<prefix>.R1.lean`、`.R2.lean`、`.R2.H1.R1.lean` | 有限例と残余 square family、または有限証明書の四分割。 | 既存依存として再利用。 |
| 全体の別還元 R3 | `reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R3.lean`、329,734 bytes | 三つの残余 endpoint family と元 Friedland 命題の同値。public な polynomial / block / pencil 補題群。 | R3 自体は上流にある。後述の研究原稿は R3 の残余や public 補題へ接続するもので、元問題の無条件解決とはしない。 |

回収先：[上流 proof / reduction](../source/other_math/upstream/)。R3 の SHA256 は `c66ca82cbd7c1c684f0bf2258cd5c177b375a9b8ce994a70c075d3031ec4fd02`。R3 には `HigherPencil.augmented_span_of_annihilator`、`CriticalHigher.Blocks.spans_of_blocks`、`CriticalLastSlice.TwoPlanes.generic_rank_of_witness` が実在する。[O1–O2]

### 3.2 その他の数学対象

| 対象・fork 枝 | 上流に存在するもの | 提出状態の判断 | まだ区別するもの |
|---|---|---|---|
| Erdős 1140、`oma/Erdos1140.erdos_1140.R1.H1.R1.H2.R1-verified` | 同 ID の reduction、H2 の finite-range proof、H1.R1 の次の reduction と H1 の prime-values proof | **本人の還元 PR [#20540](https://github.com/lefttosolve2/open-math-agents/pull/20540) は merged。** 再提出不要。 | 全問題が閉じたという意味ではない。大きい t の character-table / congruence 側の残余は別。 |
| `oma/Erdos292.erdos_292.variants.mul` | `proofs/Erdos292.erdos_292.variants.mul.lean` | 当該 target の proof は main にある。 | 本人枝と現在ファイルの完全一致や短縮改善は別確認。 |
| `oma/Erdos292.erdos_292.variants.prime_pow` | 同名 target の proof | 同上。 | 同上。 |
| `oma/Erdos292.erdos_292.variants.two_mul` | 同名 target の proof | 同上。 | 同上。 |
| `oma/AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1` | 同名 reduction | 原命題の証明ではなく、既に上流にある還元。新規の同一還元 PR は作らない。 | 未解決子に対する別の proof があればその差分のみ確認。 |
| `oma/ClassNumberProblem.class_number_problem.R1` | 同名 reduction | 還元が main に存在。 | 元の類数問題の完成を意味しない。 |
| `oma-shorter/erdos101-R2-H1-R3-H2-R1-H2-R2-H3-R3-H1` | `proofs/Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R2.H3.R3.H1.lean` | 対象 proof は main にある。 | 短縮版の本文が現在のものと違うかは回収待ち。新しい問題解決としては数えない。 |
| `oma/smooth-poincare-other-cases-r1-20261127` | `reductions/PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.lean` と複数の子還元 | 同じ目標の reduction は main に存在。 | fork commit `48f6ab54...` は「Reduce the higher-dimensional smooth Poincaré conjecture」。本文の同一性は未確認。 |
| `oma/shorter-c7a-dirichlet` | `proofs/Constant7a.two_le_irrationalityExponent.lean` | commit `e26f8e8` は GuillaumeBAUD-coder の49行短縮。現在の main は別の20行 proof。本人の未提出新成果としては除外。 | [実バイト・hash の比較](../source/other_math/dirichlet_comparison.json)。旧元形式化 @DasPechCodeWeg #286 の credit も保持。 |

Erdős 1140 の還元は \(t\le3045\) と \(t>3045\) の分割である。小範囲 proof は `classNumber K=2 → t≤19` を証明する。次の還元は prime-values と局所合同・character-table 条件を分けている。後続 proof の存在をもって全類数分類が完成したと広げない。[O1–O2, O5]

## 4. 本文を回収できた未提出候補

### F01：任意第一軸に一つの期待階数 square format

**状態：紙上証明と厳密検算。全体 Lean 未形式化。** [提出用独立原稿](../papers/FRIEDLAND_GRID_SUBMISSION.md) を完成。実際の LocalSpan と共有中心を静的照合し、小さい構成・算術の helper は別単位で新たに kernel 検証した。

回収した主資料：

- [FRIEDLAND_UNIFORM_ODD_GRID_ARMS_PROOF.md](../source/other_math/friedland_even_cauchy/FRIEDLAND_UNIFORM_ODD_GRID_ARMS_PROOF.md)
- [FRIEDLAND_EVEN_GRID_CHECKPOINT.md](../source/other_math/friedland_even_cauchy/FRIEDLAND_EVEN_GRID_CHECKPOINT.md)
- [UNIVERSAL_GRID_FIRST_AXIS_PARAMETERS.md](../source/other_math/friedland_even_cauchy/UNIVERSAL_GRID_FIRST_AXIS_PARAMETERS.md)

奇数 d≥3、\(H=(d^2-1)/2\) に対して、d×d×d の実際の arm map を、H 個ずつの U/V arm と一つの central variation で可逆にする構成である。pair-pair と singleton cross の各 determinant が非零となる個別特殊化を与え、**同じ変数への同時特殊化**を非零多項式の積で保証する。各 sector を独立に良く選べることだけで、全体が同時に良いと仮定していない。

二長軸の distinguished-center base を加えると

\[
a=d+2+dt,\quad g=d+(t+1)(d^2-1)/2,\quad m=dg
\]

で、実際の grid local span から \(\operatorname{Spans}(a,m,m,g^2)\) が得られるという紙上接続である。

偶数側の新しい checkpoint は、任意 d≥2 の 2d 長軸増分について、quotient 座標への**明示逆写像**を与える。構成は characteristic≠2 の体で成立する。この側では

\[
a=2+2dt,\quad g=d+t(d^2-1),\quad m=dg,
\quad a+2dg-2=ad^2.
\]

奇数 / 偶数の双方を合わせ、**各 a≥5 に少なくとも一つの幅 m≥a**で、dimension-count ceiling が達成されるという一般構成になる。古い parameter ノートの「all-d 幾何構成が未完成」という部分は、後続 odd proof / even checkpoint の紙上結果で更新されている。形式化の未完了は残る。

この結論は「各 a について全ての m」「全ての ordered rectangles」ではない。Friedland 全体を解いたという見出しにしない。

**形式化に必要な作業：** 実際の arm matrix の添字、coordinate support、pair-pair の直和、全 cross の座標解、center を保つ base と直和、元の `Grid.LocalSpan` / `spans_of_cell` への接続。既存私有スコープを勝手に変更せず、正当な同一ファイル移植か public bridge を作る。[O7]

### F02：marked k-plane の m≡0,1 (mod k) 族

**状態：紙上証明・GF(101) による厳密有限検算。全体 Lean 未受理。** [提出用独立原稿](../papers/FRIEDLAND_MARKED_RESIDUE_SUBMISSION.md) を完成。r₀=ab−floor(m(a+b−2)/k) を用いて自然数減算の曖昧さを除き、mixed orientation と common factors の証明接続を明記した。

回収資料：

- [FRIEDLAND_UNIFORM_K_PLUS_ONE_MARKS.md](../source/other_math/library_recovered/FRIEDLAND_UNIFORM_K_PLUS_ONE_MARKS.md)
- [FRIEDLAND_MARK_RESIDUE.md](../source/other_math/library_recovered/FRIEDLAND_MARK_RESIDUE.md)
- [UniformMarkPerturbation.lean](../source/other_math/library_recovered/UniformMarkPerturbation.lean)
- `friedland_uniform_k_plus_one.py` / `friedland_mark_residue.py` と対応する results.txt

\(k\ge2\)、\(k\le m\le\min(a,b)\)、\(m=qk+\delta\)、\(q\ge1\)、\(\delta\in\{0,1\}\)、\(r\ge m\) とし、

\[
k(ab-r)\le m(a+b-2)
\]

なら、m 個の全方向に変化する marked points と r−m 個の第三因子だけ変化する points による restricted tangent が a×b×k 全体を張る、という主張である。h≥1、mh≤r なら block gluing によって a×b×kh の ordinary tangent へ接続する。**rank が ceiling であることと、元問題の ordered / critical 条件を満たすことを最後に別途確認**する。

主機構は polynomial perturbation である。\(LA(0)=0\) および \(\ker A(0)\cap\ker LA'(0)=\{0\}\) から、ある非零 \(\varepsilon\) で injective になることを示す。Vandermonde marks、内側 block、cross rectangle、混合向き arms の実際の微分式を扱う。

先の m=k+1 版を一般 residue 版の特殊例にまとめ、重複する二つの主定理として投稿数を増やさない。例示族には 5×(4t+1)×12t、または偶数 t≥4 に対する 7×(3t+1)×(6t−3) がある。文献全体への新規性は、原稿も主張していない。

**確認済みの検算記録：** m=k+1 版は inner 8、arm 44、実際の local derivative 25、common-factor 30。residue 版は allocation 198、local derivative 36、偶数 t の算術 4,999。有限検算が任意パラメータの証明を代替しているわけではない。

**形式化に必要な作業：** polynomial perturbation と coordinate decomposition の全体、実際の R3 public 補題への接続、ブロックの再添字付け。回収した `UniformMarkPerturbation.lean` は 3,116 bytes の**非零特殊化の一補題**で、restricted tangent 全体ではない。現在は [lean_other](../lean_other/README.md) で fresh kernel check を通過したが、F02 全体の Lean 受理とは記録しない。[O8]

### F03：七枚スライス base / border / cross 証明書

**状態：原稿に明記された有限計算証明書。GF(3)/GF(5) の大きい証明書の Lean カーネル受理は未記録。**

[TensorSeven_Blocks_Verification_Readme_ja.txt](../source/other_math/library_recovered/TensorSeven_GF2_GF3_GF5_Verified_blocks/TensorSeven_Blocks_Verification_Readme_ja.txt) は以下を区別している。

| 証明書 | 体 | 行列と記録された確認 | 数学的役割 |
|---|---|---|---|
| 7×28×28 base | GF(5) | 5,488×5,670、行階数 5,488 | 偶数系列の出発点候補 |
| 7×29×29 base | GF(5) | 5,887×6,110、行階数 5,887 | 奇数系列の出発点候補 |
| 偶数 border | GF(3) | A:812×829、B:829×812、AB=I | 2 座標の増大補助 |
| 奇数 border | GF(3) | A:840×859、B:859×840、AB=I | 同上 |
| 共通 cross | GF(2) | 28×28、AB=I | 7×2×2 の cross sector |

旧 README は、\(m=83\to85\) で必要な点数の増分が 6 になり、7 点ずつ増やす grow だけでは期待階数を維持できないことを明記する。**28/29 の二つの seed と通常 grow だけで全七枚 family が閉じるとはしない。** 後続の family closure は現在、実コードと成功 CI の生ログまで回収済みで、85 base を別仮定に置いてこの段差を処理する。大きい各 seed の全てがその CI で証明されたわけではない。

同梱コードは標準 Python の exact arithmetic で検算できる。今回この担当は archive を展開・照合したが、大規模 rank 計算を新たに全実行したわけではない。

回収した小さい Lean 候補は `TensorSevenCross.fixed.lean`、`TensorSevenEvenRank.lean`、`TensorSevenOddRank.lean`。算術 ceiling の確認だけを tangent spanning と数えない。[O9]

## 5. 既存提出枝と、回収した tensor 成果の提出範囲

| 単位 | 研究系列・具体的な候補 | 現在の正確な状態 | 次の作業 |
|---|---|---|---|
| F04 | 自 fork PR #16：七枚 square family と他の第一軸への二分割 | exact ID `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1`。親は最終main e26322fと完全一致、直下還元0本、proofなし。 | [正式一ファイル unit](../submissions/friedland_seven_split/README.md)を作成。実祖先・mainを含む完全checker attempt_02_warmがexit0 / accepted、標準3公理のみ。local commitとbundle完成。remote branch / PRは未作成、live endpointは403。 |
| F05 | `research/seven-square-family-closure-20261129`、head `52d95abda6bfebd6c6181cd7f990a7b13ed6d9b9` | 全 diagnostics と workflow、run head、job、[成功生ログ](../source/other_math/seven_family_ci_log.log) を回収。七base＋五borderから全m≥7と元bounded witnessの2定理、standard axioms を確認。 | private compilation-unit suffix の条件付き検証である。新F04還元自身のCIや12仮定の無条件証明に読み替えない。 |
| F06 | 一般 cross / growth / field lift | 既存private grow、F05の一般finite-field lift、15-growth内の `CrossAllStandalone` が最終証明経路に実在する。15-growthと条件付きclosureの成功ログを回収。一般square-tailと全次元modular bridgeの最終headも回収済み。 | [F19/F20](../papers/ADDITIONAL_RESULTS_ENTRY_POINTS.md)で、隣接2 seed/border仮説とliteral modular certificate仮説を明記。新結合Leanの未受理を、先行cross/lift成功と分ける。 |
| F07 | seven-odd / seven-even / seven-85 / seven-fifteen / radix、および8×33 | 最終・成功版25 headを全回収し、23生ログと12入力mapを作成。m=7,8,10,11,13,15,17のbounded witnesses、実privateの15/85 grid、15〜83の最適growth、8×33を確認。 | [主提出原稿と12入力表](../papers/SEVEN_SLICE_CERTIFICATE_SUBMISSION.md)。主要有限kernel義務はs28/b10/b28/b85。これと別に共同統合が残る。85 quotient-onlyを実Border成功に数えない。 |
| F08 | five-five / four-square / three-even / seven-nine strip | 4枝の本文・Lean候補・有限コードを完全回収。4-squareと3-evenの数学結論は現R3のpencil screenに包含。5×5 stripと7×9 stripは literal finite certificates、全kernel未検証。欠けていた7×9×26の入力とcodeも追加回収済み。 | [追加原稿入口 F17/F18・包含表](../papers/ADDITIONAL_RESULTS_ENTRY_POINTS.md)。7×9×9 の既存 proof を再計数しない。 |
| F09 | plateau / near-critical / mixed-pencil / circuit / multi-relation / residue-seed-lift / deficit-two 等 | 優先13枝に加えfull-band最終headと零延長障害を回収。full-bandの全Spans範囲も実R3に包含。mixed・下位帯・residue-seed-lift・手法障害は量化を分けて原稿入口を整理。 | [追加原稿入口 F13〜F22](../papers/ADDITIONAL_RESULTS_ENTRY_POINTS.md)。独立したrectangular arm / circuit / mixed-pencil小単位は[4 modules / 15宣言のfresh検証](../lean_extended/README.md)に成功。一般geometry bridgeと全finite matricesは未検証。 |
| F10 | `research/friedland-uniform-short-axis-increment-20261201` | headは古い別問題の基点 `2c51b93c`。特定できる短軸増分のstatement・ファイル名・新commit・CI・原稿はない。 | 内容未特定の枝名だけの手掛かり。「未commit成果が存在する」とは推測しない。具体的な欠落ソースの識別情報がないため、既知完成成果の取り漏れ件数に加えない。§8に証拠と限界を記録。 |
| F11 | 7×9 finite proof の大量の旧 split / minimal / bool / optimized / direct 等 | 7×9 target 自体は現在上流で閉じている。 | 新しい独立数学結果にはしない。再利用可能な一般 certificate checker や、実測の改善がある proof shortening の差分だけ検討。 |
| F12 | `research/open-problem-portfolio-20261129`、head `c16c425082d6522b6ca9aff7c50d3b5df12bbe26` | 5資料を完全回収。5つのopen問題は研究計画、Erdos151 n≤7は既知小範囲、OEIS A153330は有限障害への還元。 | [算術2補題](../lean_portfolio/README.md) はfresh kernel pass。Collatz値の無限回避・25符号付き値の形式化ではない。 |

F08/F09と最後の5 headの正確な theorem statements、原稿とコードのリンク、既存への包含は [追加原稿入口](../papers/ADDITIONAL_RESULTS_ENTRY_POINTS.md) に追記した。資料回収を、その全定理のfresh kernel acceptanceと混同しない。最後のd=5族はF01の特殊例、full-bandは既存R3に包含され、独立した新解決として数えない。

原稿が参照する上流 PR [#110046](https://github.com/lefttosolve2/open-math-agents/pull/110046)、[#130198](https://github.com/lefttosolve2/open-math-agents/pull/130198) は、過去原稿では open と記録される。今回の再取得は 503 で失敗し、**現在も open であることは未確認**である。古い status を現在の確定値として転記しない。

## 6. 回収済みソースと形式化候補

### 一般 grid 枝

commit `eddfbcb385cb933c327bd0d465e779ccb841c275`、diagnostics tree `ff98b9c31f87b8a212170e5525a22f12332e6f45` の全 16 件と検証 workflow 3 件を、通常の公開 Git object 回収で全て照合した。以下は主要ファイルである。

| ファイル | 範囲 |
|---|---|
| `FRIEDLAND_EVEN_GRID_CHECKPOINT.md` | all-d 偶数増分の数学的構成と検算記録 |
| `FRIEDLAND_UNIFORM_ODD_GRID_ARMS_PROOF.md` | odd-d の一般構成・同時特殊化・残る形式化 |
| `UNIVERSAL_GRID_FIRST_AXIS_PARAMETERS.md` | universal seed parameters と旧段階の欠けた部分 |
| `GridD11Family.lean.in` | スコープ内に挿入する候補。単独完成 Lean ファイルではない。 |
| `GridD7Family.lean.in` | 同上 |
| `PrimeGridCoverage.lean` | 算術的な coverage。小補題として新たに kernel check 成功。幾何的前提は別に必要。 |
| `UniformOddPairThree.lean` | 固定した integer right-inverse と complex-surjectivity の新たな kernel check 成功。 |
| `UniformGridBlockSurjectivity.lean` | 抽象的な直積 map の全射性について新たな kernel check 成功。局所幾何構成全体の証明ではない。 |
| `check_universal_grid_params.py` | 算術検算 |

初期の未回収7件も現在は [完全manifest](../source/other_math/recovered_git/friedland_grid/MANIFEST.json) にある。`UniformOddCrossCoordinate.lean` と `UniversalGridFirstAxisArithmetic.lean` は [別の2-module・5-theorem unit](../lean_recovered_extra/README.md) で新たに検証した。`OriginalGridArmSum.lean.in`、`UniformOddGridGradedGlue.lean.in` は回収したが、完成・合格ファイルとして扱わない。初期API失敗記録は保持し、後の成功で更新した。

### Marked 系と七枚有限証明書

保存済みファイルから、marked 主原稿 2 本、Lean 候補 1 本、Python 2 本、検算結果 2 本、12 ファイルの七枚 archive を回収した。保存時点の状態は各原稿にあり、いずれも **一般 tangent theorem の Lean カーネル受理を主張していない**。

この担当は公開サービスへの書き込み、PR 作成、コメント、lease / beat / note 操作を行っていない。別作業で完了した新しい Lean 検証を §9 に反映した。**検証した宣言と、その宣言が最終定理に届く範囲**を分けて記録する。

## 7. 提出単位の推奨

### 用意した単位と次の具体的な作業

1. **F01 は独立した一般 grid 原稿として用意した。** 「各 a≥5 に少なくとも一つの square format」を主定理とし、odd/even の構成、同時特殊化、実 grid への接続をまとめた。全幅の量化は含めていない。残る作業は原稿全体の独立レビューと、元の private な幾何定義への正式な Lean 接続である。
2. **F02 は marked residue の主原稿として用意した。** m=k+1 を系とし、局所 derivative と block gluing の仮定を揃えた。一般証明と GF(101) の有限検算を区別した。未処理の残余類を含む R3.H3 全体の証明としては提出しない。
3. **F04 の正式な二子還元と F05 の条件付き七枚 closure を分けて用意した。** F04 は現 main に一ファイルだけを追加する patch と本文、local commitとbundle、実祖先を含む完全checkerのaccepted判定を揃えた。F05 は七 base・五 border を仮定する定理と実際の成功 CI の対応を確認した。未処理の有限証明書を F07 に残し、条件付き closure の検証と F04 自体の統合 kernel check を別記録にした。
4. **小補題は独立した完成 Lean 単位へ分けた。** §9 の四単位、12 proof modules / 32宣言が新たな kernel check と公理監査を通過した。`TensorSevenCross.fixed.lean` と大きい有限証明書はこの32宣言に含めていない。明示的な任意parameterのrectangular arm構成も含むが、一般rank theoremへのgeometry bridgeは別の義務である。

### 重複投稿を避けるもの

- 上流に既に存在する 7×8、7×9、Erdős 292 の三変種、Erdős 1140 の還元を、未提出の新証明として再度提出しない。
- 正規数、類数、smooth Poincaré の既存還元を、元問題そのものの解決として提出しない。
- branch 名、`Verified` という ZIP 名、commit message、Actions run 番号だけで acceptance を判定しない。
- 現在の target が既に閉じている proof-shortening は、独立の改善としての根拠と規約適合があるときだけ扱う。

## 8. 既知成果の回収範囲と、残る証明・資料

初期の raw / contents の429、公開RESTの500/503、一部MCP readのinternal errorに対し、実Git objectを用いるread-only回収へ切り替えた。既知の優先headの本文は後続Git取得で回収し、Git blobと内容hashを保存した。初期の取得失敗を現在も続く本文欠落と読み替えない。

**具体的な結果として識別できた優先群は回収済みである。** F04/F05・portfolio・Dirichlet exact target・F08/F09主要13枝、F07の最終・成功版25 headと7×9×26、最後の一般square-tail・modular bridge・d=5増分・零延長障害・full-bandの5 headを、原稿とコードの入口へ含めた。[既知成果の範囲確認](../verification/KNOWN_RESULTS_COVERAGE_REVIEW.json)。単なる枝名の全件監査ではないが、この確認済みの優先群で「具体的に価値ある結果が既知なのに最終headを未読のまま残した」ものはない。

残る作業と証拠不足は次の通りである。

- **証明の未完了：** s28/b10/b28/b85の完全kernel検証と、それらとは別の全closureの共同統合。sourceの揃った7×9全stripの統合監査・形式化。F01/F02と追加原稿の一般geometry bridge、F19/F20の結合Lean検証。これらは本文未回収ではない。
- **特定された補助資料の不足：** F22原稿が主張する20/20のnormal/derivative検算に対応するコード名・生ログは特定できない。同headの旧star検算コードをその証拠に代えない。数学的結論の全Spans範囲は実R3に包含されるため、新しい未解決結果をこの未回収ログに依存させていない。旧9-growthの統合CI readは500/403で取得できなかったが、s9の現main完成proof、b9の実Border、元private conditional-growは別の実証拠がある。欠けたCIを成功として補完しない。
- **F10は内容未特定の手掛かり：** 識別子は枝名 `research/friedland-uniform-short-axis-increment-20261201` のみで、[枝一覧](../source/other_math/all_fork_branches.json) のheadは `2c51b93c40315f0d44015065a3363a1ce9b3503f`。[実commit記録](../source/other_math/fork_main_git_commit.json) は2026-11-28の既存Tunnell proofを示す。短軸増分の新しいstatement、ファイルパス、ソースhash、CI番号、保存原稿は、この取得範囲では存在を特定できていない。旧会話の内容取得も利用できず、復元できるソースの識別情報がない。「未commitで完成した結果がある」という推測はしない。具体的なファイルが分かれば再開できるが、既知の独立成果の欠落としては数えない。
- **全枝を読んだとはしない：** 133 tensor枝の全本文について、採用credit・細かい実装改善・全履歴を一致比較したわけではない。既に上流で閉じた7×9の多数の実験枝や、内容不明の枝名を全て独立未提出成果へ変換しない。追加原稿の独立数学レビューと文献上の新規性確認も残る。

上流提出済みと判明した結論は除外し、具体的な未提出原稿・計算証明書・再利用可能な補題を提出準備へ集約した。完成した成果、条件付き成果、既存結果の別構成、未検証の候補を同じ受理状態にまとめない。


## 9. 今回作成した具体的な提出材料と検証更新

- [F01 一般 grid 原稿](../papers/FRIEDLAND_GRID_SUBMISSION.md)：正確な奇数族・全 d 増分、共有中心、元 private Grid 接続。
- [F02 marked residue 原稿](../papers/FRIEDLAND_MARKED_RESIDUE_SUBMISSION.md)：全 k の残余0/1、局所微分、外側arm、block gluing。
- [追加成果 F13〜F22 の原稿入口と包含表](../papers/ADDITIONAL_RESULTS_ENTRY_POINTS.md)：元の全文・コード・量化・未完了義務を分ける。d=5族とfull-bandの包含も明記。
- [F07 七枚finite/growth・8×33・7×9×26の主原稿と12入力map](../papers/SEVEN_SLICE_CERTIFICATE_SUBMISSION.md)：source、CI、生ログ、型と点数、四つの未受理有限項目、共同統合の残りを整理。
- [七枚二子還元の一ファイル PR unit](../submissions/friedland_seven_split/README.md)：コード、本文、patch、lint、構造上の適格性記録、基点31c30ca上のlocal commit 8d17c3cと検証済みbundle。最終main e26322fとの関連ファイル互換性も確認。実祖先・guard・提出mainの完全checkerはexit0 / accepted、標準3公理のみ。remote branch / PRは未作成。元Erdős1052 R2とは別の正式提出候補である。
- [lean_other](../lean_other/README.md)：5 modules / 10 theorem declarations の新kernel検証。
- [lean_recovered_extra](../lean_recovered_extra/README.md)：2 modules / 5 public theorem declarations の新kernel検証。前項と重なる算術意味を件数だけで新結果に足さない。
- [lean_portfolio](../lean_portfolio/README.md)：5,8 coin 算術の1 module / 2 theorem declarations の新kernel検証。
- [lean_extended](../lean_extended/README.md)：rectangular arm 5、combined-arm 4、deficit-two Vandermonde 4、mixed-pencil elementary 2、計4 modules / 15宣言の新kernel検証。全public statementは回収原文と一致。仮説として与えるbasis-injectivityや、未完成の幾何glueを解消したとはしない。

いずれも正確な declaration、pin、source hash、axiom audit の範囲でのみ新しい検証成功を主張する。四単位32宣言の形式検証は、Friedland全体や一般tangent構成全体の形式化ではない。同一Vandermonde sourceは一度だけ数えた。

配布全体のfresh検証は、Erdős側の鎖7 modules/32宣言と源上界1 module/9宣言を合わせた **6パッケージ・20 proof modules・73異なる監査名**である。[現ソースと成功記録の照合](../verification/FRESH_RELEASE_SOURCE_AUDIT.json)。これは73個の独立数学成果という意味ではない。旧源予算9 modules/29公理出力の歴史的再監査、旧phase9の66ソース回収、F07の過去CI成功、正式R2とF04の各一ファイル統合受理は、この20/73へ加算していない。F07は四つの主要有限kernel義務 s28/b10/b28/b85 と、それらとは別のjoint formal connectionを残す。
