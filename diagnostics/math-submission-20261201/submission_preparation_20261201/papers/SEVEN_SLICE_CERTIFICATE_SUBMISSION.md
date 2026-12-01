# 七枚 square family：実証明書、受理済み構成、残る四つの有限カーネル義務

2026-12-01 UTC。@miracleyacchi-lab の研究枝から回収した成果を、正確な型・source・実行ログに対応させた提出用原稿兼証明入口である。既存の block growth / grid gluing は上流の元著者に帰属し、主上流 source の credit を保持する。これらをまとめた新しい無条件の七枚 family の Lean proof PR はまだ受理されていない。

## 1. 回収で確定した成果

七枚有限証明書と最後の CI 記録を優先し、関連 **25 head、延べ472 source/workflow files** を回収した。診断 source は延べ145ファイルで、Git blob による重複除去後は47種類である。83種類の source/workflow blob すべてを保存バイトと照合した。これらは定理数や新しい Lean module 数を意味しない。[回収総計](../source/other_math/recovered_git/priority_seven/TOTAL_RECOVERY.json)、[23本の生ログとhash](../source/other_math/recovered_git/priority_seven/CI_LOG_MANIFEST.json) に固定した。

新たに再取得した過去の成功ログから、次を区別できた。

- 七枚の幅 `m=7,8,10,11,13,15,17` には、期待点数の **bounded integral full tangent witness** を出力する radix 証明の成功 job がある。
- 元の private `Spans` を使う **`7×15×15`、45点**と **`7×85×85`、289点**の grid 証明が成功していた。
- 元の private `grow` に実際の15 base・15 border・crossを渡し、全 `t≥0` の `Spans 7 (15+2t) (15+2t) (45+7t)` と、`t<35`、すなわち奇数幅15〜83での最適点数を結論する構成が成功していた。
- `Border 7 9 2 25 7` と `Border 7 15 2 45 7` は、同じ係数式を持つ実際の境界接空間に接続する定理まで成功していた。85 border の quotient-only 成功とは区別する。
- 別の有限結果 **`8×33×33`、121点**は元の private `Spans` で受理済みのログを持つ。**`7×9×26`、41点**は正確な有限体証明書・入力factor・独立監査コードを回収済みだが、当該有限定理の Lean 受理を主張しない。

ここで「成功」は、新たに全計算を再実行した意味ではない。固定 head の workflow、job の conclusion、実際の標準公理出力、成功マーカーを今回回収して照合した意味である。

## 2. 元の定義と、異なる証明の接続

基準は [元の private source](../source/other_math/upstream/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean)、blob `673c04b5d83642f872bcde896424ac50edd7ae1e` である。ビルド基点 `31c30ca6899c6dd1a66b267570edeed880b662a1` から最終取得main `e26322f602db05ee63eb5fc67dc7343af1391b23` でも同じblobであることを [限定した最終比較](../verification/FINAL_MAIN_COMPATIBILITY.json) で確認した。

`Spans a b c r` は、r個の三因子 `x,y,z` を選び、任意の複素 tensor `T` を実際の三変分

\[
T_{ijk}=\sum_{t<r}\bigl(u_{ti}y_{tj}z_{tk}+x_{ti}v_{tj}z_{tk}+x_{ti}y_{tj}w_{tk}\bigr)
\]

で表す命題である。radix の `bounded_square` は各 factor を `Fin (2(7m²)+1)` に制限した同じ式を結論する。`x,y,z` を `.val` から複素数へ写せば、同じ点数の `Spans` になる。これは幾何的な追加仮定を要しない変換だが、今回その変換を全12入力と一緒に単一 module へ統合して kernel check したわけではない。

`Border a d h base extra` は、`Fin h ⊕ Fin d` の両長軸を使う。境界 `j.isLeft ∨ k.isLeft` 上で、extra個の新点の三変分と、base個の旧点が持つ新h座標方向の二変分が全 tensor を張る命題である。旧点に許されない変分や任意の自由行列要素を足した定義ではない。

9と15の public copied `OMA.BorderLinearBridge.Border` の定義本文は、この private 定義と空白を除いて一致した。[定義比較記録](../source/other_math/recovered_git/priority_seven/BORDER_TYPE_COMPARISON.json) がある。さらに元の same-source scope で `original_border_seven_nine` と `original_border_seven_fifteen` を受け取る成功ログがあるため、単なる同じ行列サイズの比較に留まらない。

## 3. 既存 closure の12入力の対応表

[closure source](../source/other_math/recovered_git/seven_family/diagnostics/SevenSquareFamilyClosure.lean) の commit は `52d95abda6bfebd6c6181cd7f990a7b13ed6d9b9`、SHA256 は `401f9e9d7afcfeecf9c3fa63b501a79475adbedf7e6586887039855fb7a12423`。run [46203442290](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203442290)、job `141160611457` が、12仮定を残した `seven_square_spans_of_seeds` と `seven_square_bounded_of_seeds` を受理した。[生ログ](../source/other_math/seven_family_ci_log.log) は標準の `propext`, `Classical.choice`, `Quot.sound` を記録する。

以下の `Spans` と `Border` は上記の元 private 型を指す。機械可読の [全12入力 map](../source/other_math/recovered_git/priority_seven/SEVEN_CLOSURE_INPUT_MAP.json) には、各 commit に加えて使用 source・generator・template・workflow の Git blob SHA、SHA256、ログ hash、未接続点を保存した。生成された Lean 全文の別 hash をログが出していない場合、保存した **生成入力一式** の hash を生成結果自体の hash と偽らない。

| 入力と必要な型 | 固定 source commit | 具体的宣言 | 検証 run / job と現在の限定 |
|---|---|---|---|
| `s7: Spans 7 7 7 19` | [`ab373091567aa58c1ab9b9b32b453bcfe797545a`](../source/other_math/recovered_git/priority_seven/seven-square-radix-kernel/MANIFEST.json) | `OMA.TangentRadixSquare.bounded_square (generator parameter m=7)` | [run 46203278306](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203278306) / job `141160109591`。成功。bounded factors から Spans への統合変換は未実行。 |
| `s8: Spans 7 8 8 22` | [`ab373091567aa58c1ab9b9b32b453bcfe797545a`](../source/other_math/recovered_git/priority_seven/seven-square-radix-kernel/MANIFEST.json) | `OMA.TangentRadixSquare.bounded_square (generator parameter m=8)` | [run 46203278306](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203278306) / job `141160109781`。成功。7×8 の既存上流 proof と重複する数学例。統合変換は未実行。 |
| `s9: Spans 7 9 9 25` | [`31c30ca6899c6dd1a66b267570edeed880b662a1`](../source/other_math/upstream/proofs/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R2.H1.lean) | `OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2.H1` | 当該 complete proof は現 main に存在。今回、新たな元 proof の CI run/job は回収していない。別の旧 unconditional-growth CI 取得は500/403で未完了。 |
| `b9: Border 7 9 2 25 7` | [`501733c8c1c10134fd588686bace06be5a89a9ca`](../source/other_math/recovered_git/priority_seven/seven-nine-border-exact-link/MANIFEST.json) | `OMA.SevenNineBorderKernel.exact_border_seven_nine` | [run 46177995030](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46177995030) / job `141080955020`。成功。実 private Border と conditional grow の接続も run 46178043449 / job 141081101033 で成功。 |
| `s15: Spans 7 15 15 45` | [`da763ee3b14ff98b58a51f55d3ce3985fb63bb9c`](../source/other_math/recovered_git/priority_seven/seven-15-grid-gf3/MANIFEST.json) | `SixSliceCertificate.Grid15.square15` | [run 46192880483](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46192880483) / job `141127466490`。成功。実 private Spans。15-growth の same-source 統合でも成功。 |
| `b15: Border 7 15 2 45 7` | [`c365d742d5888441062301342f5825aef7be0084`](../source/other_math/recovered_git/priority_seven/seven-fifteen-border-exact-link/MANIFEST.json) | `OMA.SevenFifteenBorderKernel.exact_border_seven_fifteen` | [run 46182963429](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46182963429) / job `141096458088`。成功。15-growth の実 private Border 接続も成功。 |
| `s85: Spans 7 85 85 289` | [`90c06d2faa57da26df09b3d597229c138d21667a`](../source/other_math/recovered_git/priority_seven/seven-85-grid-gf3/MANIFEST.json) | `SixSliceCertificate.Grid85.square85` | [run 46183422419](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46183422419) / job `141097892545`。成功。実 private Spans、289点。closure 全体との共同統合は未実施。 |
| `b85: Border 7 85 2 289 7` | [`748966b0f493df4ac070f6d798516cbc3b56897e`](../source/other_math/recovered_git/priority_seven/seven-85-border-actual-match-fix/MANIFEST.json) | `OMA.Border85Blocks.exact_border_seven_eighty_five (generated candidate)` | 新修正版 head の run は0件。旧 full actual-match run 46203214970 は観測時queued。quotient / grouped の部分成功で置き換えない。 |
| `s10: Spans 7 10 10 28` | [`c9fcd554cae957fda9ecafb3617f446e599bd2b6`](../source/other_math/recovered_git/priority_seven/seven-even-square-radix/MANIFEST.json) | `OMA.TangentRadixSquare.bounded_square (generator parameter m=10)` | [run 46199085711](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46199085711) / job `141160241986`。この job は成功。run全体のfailureはm=28側による。統合変換は未実行。 |
| `b10: Border 7 10 2 28 7` | [`42c1ec950bfca05e9a0ec1a859df74ade1ef2c0e`](../source/other_math/recovered_git/priority_seven/seven-even-border-gf11-kernel/MANIFEST.json) | `OMA.EvenBorderKernel.exact_even_border (generated m=10)` | [run 46198956995](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46198956995) / job `141159671431`。GF(11)の全積検算は完了。Leanはexit143で最終定理未受理。 |
| `s28: Spans 7 28 28 90` | [`c9fcd554cae957fda9ecafb3617f446e599bd2b6`](../source/other_math/recovered_git/priority_seven/seven-even-square-radix/MANIFEST.json) | `OMA.TangentRadixSquare.bounded_square (generator parameter m=28)` | [run 46199085711](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46199085711) / job `141160240715`。GF(2)の全5488 inverse images検算は完了。Leanはexit143で最終定理未受理。 |
| `b28: Border 7 28 2 90 7` | [`42c1ec950bfca05e9a0ec1a859df74ade1ef2c0e`](../source/other_math/recovered_git/priority_seven/seven-even-border-gf11-kernel/MANIFEST.json) | `OMA.EvenBorderKernel.exact_even_border (generated m=28)` | [run 46198956995](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46198956995) / job `141159671185`。GF(11)の全積検算は完了。Leanはexit143で最終定理未受理。 |


**「四つが残る」の正確な意味。** 上表の source が供給する型と点数を固定すると、有限の数学的入力で final kernel acceptance が確認できていない主要項目は

\[
\operatorname{Spans}(7,28,28,90),\quad
\operatorname{Border}(7,10,2,28,7),\quad
\operatorname{Border}(7,28,2,90,7),\quad
\operatorname{Border}(7,85,2,289,7)
\]

である。s9は既存 main の完成 proof を用いる。これとは別に、各生成ファイルの `OMA.TangentRadixSquare.bounded_square` という同名宣言の整理、bounded factorsの変換、private source-unit 内での共存、全 closure の統合 kernel check が残る。「四つ以外の作業はすべて形式化済み」や「全七枚 family が既に Lean 受理済み」を意味しない。

### 3.1 四つの未受理項目の正確な有限証拠

| 項目 | 実際の有限検算 | 実際に残る点 |
|---|---|---|
| s28 | [radix job 141160240715のログ](../source/other_math/recovered_git/priority_seven/seven-even-square-radix/CI_JOB_141160240715.log) は `RADIX_INVERSE_EXACT m=28 rows=5488 cols=5670` と生成完了を出力。generator は全5488基底像の復元を検算する。 | 後続Leanがexit143。48-row chunk pilotは全5488行の証明にならない。 |
| b10 | [job 141159671431](../source/other_math/recovered_git/priority_seven/seven-even-border-gf11-kernel/CI_JOB_141159671431.log)：GF(11)、308×329、94,864個の積成分。generatorは元border行列との一致と `AB=I (mod 11)` をassertする。 | 後続Leanがexit143。`OMA.EvenBorderKernel.exact_even_border` の最終公理出力なし。 |
| b28 | [job 141159671185](../source/other_math/recovered_git/priority_seven/seven-even-border-gf11-kernel/CI_JOB_141159671185.log)：GF(11)、812×829、659,344個の積成分。 | 同上。|
| b85 | [run 46198605939 / job 141145408271](../source/other_math/recovered_git/priority_seven/seven-85-border-gf11/CI_JOB_141145408271.log) は **実際の2408×2423境界行列** のGF(11)階数2408を確認。 | 数学的有限証明書と完全Lean証明の区別を保持する。完全actual-matchの最終受理なし。 |

exit143はログが示す終了コードであり、その原因をメモリ不足・数学的誤り・timeoutのいずれかと独断しない。

85には二つの受理済み部品がある。[run 46188982970 / job 141115214165](../source/other_math/recovered_git/priority_seven/seven-85-structured-success/CI_JOB_141115214165.log) は `structured_quotient_surjective` まで、[run 46203214963 / job 141159909296](../source/other_math/recovered_git/priority_seven/seven-85-border-grouped-matrix/CI_JOB_141159909296.log) は `grouped_surjective` と `original_surj_of_grouped` までを検証した。前者はGF(11)のstructured quotient、後者は再添字付け・条件付き組立の定理である。**これらを `Border 7 85 2 289 7` の成功と数えない。** 修正後の生成器・actual match template・field lift・certificateを一つの完全な定理に接続する必要がある。

## 4. 独立に提出価値のある完成した構成

### 4.1 奇数幅15〜83の最適七枚 tangent

[固定source manifest](../source/other_math/recovered_git/priority_seven/seven-fifteen-growth/MANIFEST.json)、commit `5d963764c964d7b4d9352a073a0fab7fcf4e3b25` の workflow は、元 private sourceを変更せず同じ compilation unit に15 base、exact 15 border、Crossを追加する。

[run 46192877744](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46192877744)、job `141127457681` の[生ログ](../source/other_math/recovered_git/priority_seven/seven-fifteen-growth/CI_JOB_141127457681.log) は

\[
\forall t\in\mathbb N,\quad
\operatorname{Spans}(7,15+2t,15+2t,45+7t)
\]

と、`t<35` のとき期待点数を使う `optimal_seven_fifteen_to_eighty_three` を標準3公理で受理している。全tの証明であっても、`t≥35`で最適点数を主張していない。幅85から期待点数に一段の変化があり、別の85 seedが必要である。

これは unbounded square family 全体を閉じる定理ではないが、具体的な無条件の構成と、その最適範囲を含む再利用可能な検証済み成果である。元の private 定義を使う same-source 診断を、そのまま独立 import 可能な公式 `OMA.solution` と同一視しない。

### 4.2 その他の七枚 finite bounded witnesses

`m=7,8,11` は最終 radix head `ab373091567aa58c1ab9b9b32b453bcfe797545a`、`m=13,15,17` は成功 head `102c0709d4d58fab31dd8bb3bc448f39e64bf48a` に対応する。後者の [source一式](../source/other_math/recovered_git/priority_seven/seven-square-radix-success-13-15-17/MANIFEST.json) と各jobログを保持した。

| m | 点数 | run | 成功job |
|---:|---:|---:|---:|
| 7 | 19 | 46203278306 | 141160109591 |
| 8 | 22 | 46203278306 | 141160109781 |
| 10 | 28 | 46199085711 | 141160241986 |
| 11 | 32 | 46203278306 | 141160109839 |
| 13 | 39 | 46198651832 | 141145543832 |
| 15 | 45 | 46198651832 | 141145543661 |
| 17 | 52 | 46198651832 | 141145543808 |

全行の実際の最終宣言は `OMA.TangentRadixSquare.bounded_square` で、標準3公理を出力している。失敗した旧直接enumerationを、後のradix成功より新しい結果として扱わない。7×8は既に上流 proof があり、13/15/17には既存のgrowth範囲と重複がある。新しい独立数学結果の件数として単純に七件を加えず、証明書実装の再利用単位として保存する。

## 5. F01に付随する8×33×33の受理済み有限例

commit `7ea29342bc14a3eecb27613290cb524ea8874bf0` の [source一式](../source/other_math/recovered_git/priority_seven/eight-33-grid-gf3/MANIFEST.json) を完全回収した。run [46203809329](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203809329)、job `141161748277` の [実ログ](../source/other_math/recovered_git/priority_seven/eight-33-grid-gf3/CI_JOB_141161748277.log) は `SixSliceCertificate.GridEight33.square33`、すなわち元 private `Spans 8 33 33 121` を標準3公理で受理している。

\[
\frac{8\cdot33^2}{8+33+33-2}=121
\]

なので、実 tangent witness と既存 generic-rank bridge から期待階数121の有限formatになる。これは [F01一般grid原稿](FRIEDLAND_GRID_SUBMISSION.md) の一例であり、同原稿の任意d・任意tの一般構成全体を形式化したわけではない。`EightThirtyThreeGridAudit.lean.in` 単体を独立完成moduleと数えず、workflowが生成した same-source compilation unit の成功として扱う。

## 6. 7×9×26と、固定7×9 rectangular strip

commit `b6d4c432e18d777080b7022f620f5a4ad817651e` の [元原稿](../source/other_math/recovered_git/priority_seven/friedland-seven-nine-twenty-six-gf3/diagnostics/SEVEN_NINE_TWENTY_SIX_GF3.md)、[41組のliteral factors](../source/other_math/recovered_git/priority_seven/friedland-seven-nine-twenty-six-gf3/diagnostics/seven_nine_twenty_six_gf3_factors.json)、[exact audit code](../source/other_math/recovered_git/priority_seven/friedland-seven-nine-twenty-six-gf3/diagnostics/certify_seven_nine_twenty_six_gf3.py) を回収した。

各factorはbase-three wordであり、実際の全1638×1722接空間行列をGF(3)上で復元する。元原稿はrank1638のC++、NumPy、標準Pythonという独立検算経路を区別する。今回の作業はsourceと固定入力の回収・静的レビューで、新たにこの大型行列を再計算したわけではない。headへのActions一覧は0件で、Lean受理を主張しない。

\[
\left\lceil\frac{7\cdot9\cdot26}{7+9+26-2}\right\rceil
=\left\lceil\frac{1638}{40}\right\rceil=41.
\]

GF(3)で非零の整数minorは複素数でも非零なので、有限計算証明書の結論はこの単一formatのgeneric rank41である。GF(2)の500回の試行でrank1637までだったことをGF(2)での不可能性と呼ばない。

既回収の [7×9×c、9≤c≤25のGF(2) strip](../source/other_math/recovered_git/extended/friedland-seven-nine-rectangular-strip-20261129/diagnostics/SEVEN_NINE_RECTANGULAR_STRIP.md) と、[multi-relationの8anchor](../source/other_math/recovered_git/extended/friedland-multi-relation-partition-20261130/diagnostics/FRIEDLAND_MULTI_RELATION_PARTITION.md) `c=28,30,32,35,37,41,44,47` を合わせると、元研究が報告する9≤c≤47の固定stripについて、欠けていたc=26のsourceも揃った。8anchorから27〜47への同順位projectionは原稿に明記されている。全stripの統合した形式検証・再監査は別作業である。c=9は既に上流の完成proofがあり、これを新しい未提出解決として再計数しない。

## 7. 提出の単位と残る作業

- [七枚対その他の正式二子還元](../submissions/friedland_seven_split/README.md) は、exact parent、source、最小一ファイル差分、基点31c30caからのlocal commitとbundleを用意した独立の正式PR候補である。最終main e26322fでも親・検証規則・空き枠は互換。新たな通常の完全checkerは実祖先・guard・提出main・公理監査まで成功し、[attempt_02_warm](../verification/friedland_integrated/attempt_02_warm/verdict.json) がexit0 / acceptedを返した。初回の祖先faultは履歴に保持する。[段階別記録](../submissions/friedland_seven_split/verification/integrated_status.json)。これは本稿のfinite kernel成功とは独立した正式還元自身のlocal統合受理であり、GitHub上のPR・CIは未完了である。
- 本稿は受理済みfinite witnesses、15-growth、8×33と、未受理の四有限kernel義務を引き継ぐcode packageの入口である。原稿・source・ログを提出可能な研究単位として揃えた。
- 7×9×26および9〜47 stripはexact finite certificatesを備える別のcomputer-assisted結果である。必要な現catalog targetと全kernel接続が確定するまでは、より強いR3.H3などの完成proofとして出さない。
- 85のquotient-only成功、48-row pilot、失敗run内の成功job、過去の成功と現在の元sourceを厳密に分けた。残る課題を新しい数学的仮説と形式化・実行上の義務に分けて扱う。

上流採用済みの7×8、7×9を重複提出せず、現在のsourceに存在することと、本人のどのcommitが採用されたかも区別する。全未提出枝のsource・CIを完全に評価したという主張は、ここで回収した具体的範囲を越えて行わない。
