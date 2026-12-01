# 未提出の数学成果：提出用パッケージ

作成日：2026-12-01 JST。原 Erdős 1052 H2 と一般素数鎖、Friedland/tensor rank、その他の既往研究を対象とする。**証明コード、提出差分、PR 本文、正確な定理の一覧、検証ログを含む。** 元の未解決問題を解決したというパッケージではない。

配布 ZIP の `math_submission_20261201/` が成果本体である。隣の `publication/` には、この本体を一つの研究 commit として取り込む `research.bundle`、正確な commit と SHA-256 の記録、公開手順を収める。二つの正式還元については、本体内にそれぞれ別の一ファイル commit と bundle を用意した。

## まず開くファイル

| 目的 | ファイル |
|---|---|
| 成果の数学的内容と残る壁 | [RESEARCH_RESULTS.md](submission_preparation_20261201/release/RESEARCH_RESULTS.md) |
| 正式 PR の作成方法・GitHub エラー時の扱い | [SUBMISSION_GUIDE.md](submission_preparation_20261201/release/SUBMISSION_GUIDE.md) |
| 今回の検証・公開状況を機械的に確認 | [STATUS.json](STATUS.json) |
| 原 Erdős 1052 系の全成果単位 | [ERDOS_SUBMISSION_INVENTORY.md](submission_preparation_20261201/inventory/ERDOS_SUBMISSION_INVENTORY.md) |
| Friedland とその他の枝の成果・重複判定 | [OTHER_MATH_SUBMISSION_INVENTORY.md](submission_preparation_20261201/inventory/OTHER_MATH_SUBMISSION_INVENTORY.md) |
| 旧 Lean の実際の定理名と仮定 | [OLD_LEAN_THEOREM_CATALOGUE.md](submission_preparation_20261201/inventory/OLD_LEAN_THEOREM_CATALOGUE.md) / [signature JSON](submission_preparation_20261201/inventory/OLD_LEAN_THEOREM_CATALOGUE.json) |

## 1. 正式な還元 PR の候補

### Erdős 1052：葉数・内部例外数への R2

実際の両森の葉数 L と内部例外数 K が共に有界なら、明示再帰 A(L₀,K₀) により max(a,e) が有界であるという結果を、一ファイルの還元に移植した。原 H2 の前提をそのまま繰り返し、「葉数の一様有界性」「固定葉数での内部例外数の一様有界性」の二子に分ける。偶数 e も含む元の定義を維持する。

- [提出ソース](submission_preparation_20261201/submissions/erdos1052_r2/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean)
- [PR 本文](submission_preparation_20261201/submissions/erdos1052_r2/PR_BODY.md)
- [提出用の一ファイル差分](submission_preparation_20261201/submissions/erdos1052_r2/submission.patch)
- [修正 commit の Git bundle](submission_preparation_20261201/submissions/erdos1052_r2/submission.bundle)、[元版からの修正記録](submission_preparation_20261201/submissions/erdos1052_r2/LOCAL_COMMIT.json)
- [提出設定](submission_preparation_20261201/submissions/erdos1052-r2.json)
- [実際の統合検証記録](submission_preparation_20261201/verification/r2_integrated/run.json)

**修正版は、最新の公式 checker をローカルで実行した全体検査に accepted となった。** 実際の5祖先、整数から森への bridge、main、元の正確な target との照合、公理監査を含む。[成功 verdict](submission_preparation_20261201/verification/r2_integrated/attempt_03_bridge_fixed/verdict.json)を同梱した。

元の公開版3fccには bridge の積の型注釈にエラーがあり、一箇所を明示的な `Finset.prod` へ直した。修正 commit は `1a2101e6b3a825c81fa03d9e12a48ce3e400ed95`、元の公開 head の直接の子である。raw原本と失敗ログを保存し、受理の対象は修正版だけとする。上流 PR 作成は以前に接続の403で拒否され、その後の作成成功は確認していない。ローカルの全体受理とGitHubのCI・マージは区別する。

全体検証の基点は `31c30ca6899c6dd1a66b267570edeed880b662a1`。最後に取得した main `e26322f602db05ee63eb5fc67dc7343af1391b23` でも、両還元の実祖先8ファイルと規約・検証関連9ファイルが同一であり、提出予定の枠が Git tree 上で空いていることを[照合した](submission_preparation_20261201/verification/FINAL_MAIN_COMPATIBILITY.json)。

### Friedland：七枚 square family と残余への R1

既存の残余 square 命題から、「全 7×m×m、m≥7」と「第一軸が7でない残り」を切り出す二子還元である。親は現 main に存在し、直接の R1 枠が空いていることを確認した。古い自 fork PR #16 の枝をそのまま上流向けとせず、本流からの差分を新規一ファイルだけにした。

- [提出ソース](submission_preparation_20261201/submissions/friedland_seven_split/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.lean)
- [PR 本文](submission_preparation_20261201/submissions/friedland_seven_split/PR_BODY.md)
- [一ファイル差分](submission_preparation_20261201/submissions/friedland_seven_split/submission.patch)
- [作成済み commit の Git bundle](submission_preparation_20261201/submissions/friedland_seven_split/submission.bundle)、[実際の照合記録](submission_preparation_20261201/submissions/friedland_seven_split/verification/local_bundle.json)
- [対象・空き枠・祖先の確認](submission_preparation_20261201/submissions/friedland_seven_split/ELIGIBILITY.json)
- [提出設定](submission_preparation_20261201/submissions/friedland-seven-split.json)

**この一ファイル還元も、通常の公式 checker をローカルで実行した全体検査に accepted となった。** 実際の3祖先、提出 main、元の正確な target との照合、公理監査を含む。[成功 verdict](submission_preparation_20261201/verification/friedland_integrated/attempt_02_warm/verdict.json)と初回失敗の履歴を保存した。初回は祖先の構築中に止まったが、同じソース・設定の再実行が成功し、提出ソースを変更せずに全体受理へ到達した。作成済み local commit は `8d17c3c15051e77a943e28d1aa026e2736fbb73d`。GitHub 上の PR・CI・マージの成功はまだ確認していない。

別途、七つの base と五つの border 仮定から全七枚 square family を導く条件付きコードの独自 CI 成功も回収した。その12仮定の証明や、この新しい正式還元の公式 CI 受理と同一視しない。

## 2. 今回のカーネル検証に合格した独立成果

### 一般素数鎖

[Lean パッケージ](submission_preparation_20261201/lean_new/README.md)には、任意整数倍率 mᵢ≥2 の素数鎖

\[
p_{i+1}+1=m_i p_i,\qquad A_{i+1}=m_i A_i
\]

について、正端点欠損 `Dp_N=CA_N+E` からの明示有限上界と、A₀=1 の無限列の正規化極限の存在・無理性の完全なコードがある。有限版では

\[
H=D+E,\quad R=2D+E,\quad Q=DR!,\quad
B_0=\max(p_0,R^2),\quad B_{k+1}=(RB_k)R^{HRB_k}
\]

により `pᵢ,N≤B_Q` を得る。倍率の素因数に制限はない。有限上界は極限操作・ESS に依存しない。

素数鎖の定理だけから、複数成分の森で `L 有界 ⇒ K 有界` が従うことはまだ示していない。

さらに、初項を含む順序付き積 `∏ᵢ₌₀ᴺ(pᵢ+1)/pᵢ=(p₀+1)/(p_N/A_N)` と、その正の無理極限への収束まで同じパッケージで形式証明した。新しい素数鎖の一式は7モジュール・32定理で、全て今回のカーネル検証と個別公理監査に合格している。

### 旧成果から完成・再検証した補助コード

| 単位 | 実際に形式証明した範囲 | 入り口 |
|---|---|---|
| 5進源の一様上界 | 完全 balance の下で `v₅(2ᵃ+1)≤2`。213行の元ソースを変更せず再検証 | [原ソース](submission_preparation_20261201/source/five_source_prior/Erdos1052FiveSourceBound.lean)、[今回の検証](submission_preparation_20261201/verification/five_source_recheck/README.md) |
| Friedland の先行補助群 | 非零特殊化、固定行列の右逆、算術被覆、抽象直積全射、exact ceiling | [lean_other](submission_preparation_20261201/lean_other/README.md) |
| 追加 grid 補題 | cross 座標作用の明示解、全 a≥5 の算術パラメータ候補 | [lean_recovered_extra](submission_preparation_20261201/lean_recovered_extra/README.md) |
| 長方形・arm 回路の補題 | 長方形 grid、combined-arm、deficit-two の線形代数と mixed-pencil の独立算術 | [lean_extended](submission_preparation_20261201/lean_extended/README.md) |
| 5,8 の貨幣算術 | n≥28 の表現と小さな障害への限定。古典的補助結果 | [lean_portfolio](submission_preparation_20261201/lean_portfolio/README.md) |

各パッケージに `verify.py`、元ソースとの対応、成功したコンパイラ出力と個別公理監査を同梱した。Lean 4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` を固定する。必要な SDK や Mathlib キャッシュはこのアーカイブには入れず、再現時に明示パスを渡す。

今回あらためて検証した6パッケージの合計は、**20証明モジュール・73個の相異なる監査済み公開宣言**である。別に保存した旧66モジュールの歴史的検証記録は、このfresh集計に加算していない。

## 3. 旧 Erdős 研究パッケージを省略せず保存

[`source/phase9/`](submission_preparation_20261201/source/phase9/README.md) は公開 commit `378456cea23de1fc2c0374bb6c5925e84e9a35de` の全282ファイルを回収したもの。66 Lean ソース全てのバイトが当時の SHA-256 と一致する。[回収記録](submission_preparation_20261201/verification/phase9_full_source_recovery.json)と当時の全検証記録を保存した。

両森の完全な定義、二葉分類、葉数下界、円分因子と divisor count、完全五進商の純鎖障害、明示 A(L,K)、全森の尾部、正確な根積、次の境界拡張、分岐ペナルティ、dyadic digits、条件付き S-unit 議論を含む。全奇数 e に適用する26根候補排除の証明書と監査もここに保存する。

今回の新しい紙上・計算結果は [`research_resume_20261201/`](research_resume_20261201/README.md) に元の一式を保存する。正端点・無理性の紙上証明、複数 ray の障害、鎖外頂点数を固定した有限性、全分岐有理ポテンシャル、付値費用の packing を含む。古い README の「新規 Lean 0」はその作成時点の記録であり、今回の新パッケージの検証結果を取り消すものではない。

さらに、旧台帳で原証拠の再照合を要した16コミットの資料も回収した。[旧成果の提出原稿](submission_preparation_20261201/papers/ERDOS_PRIOR_RESULTS_SUBMISSION.md)には、`e≤a·2^a`、源別の指数予算、子孫の付値上界、偶数源の非終端部分、奇数aの約数予算、67倍指数のLucas–Pratt証明書をまとめた。源予算の9モジュール・29公理出力は歴史的な成功記録と実ソースを照合したもので、今回の20/73とは別の集計である。67の整数証明書は今回31素数分を再実行して成功した。

## 4. Friedland の完成原稿と既存成果との重複

- [一般 grid の原稿](submission_preparation_20261201/papers/FRIEDLAND_GRID_SUBMISSION.md)：各 a≥5 に少なくとも一つの期待階数 square 幅と二つの無限パラメータ族。
- [marked residue の原稿](submission_preparation_20261201/papers/FRIEDLAND_MARKED_RESIDUE_SUBMISSION.md)：m≡0,1 (mod k) の restricted tangent と、その gluing。
- [七枚スライスの証明書と残る有限入力](submission_preparation_20261201/papers/SEVEN_SLICE_CERTIFICATE_SUBMISSION.md)：12入力の型・ソース・CIログを対応させ、未確認のbase/borderと全体接続を明示。7×15・7×85・奇数幅のgrowth・8×33・7×9×26も含む。
- [その他の成果一覧](submission_preparation_20261201/inventory/OTHER_MATH_SUBMISSION_INVENTORY.md)：追加の長方形 grid、deficit・残余 seed・方法上の障害、有限証明書、七枚の条件付き closure の出典と範囲。

最後の回収では、隣接する二組の seed/border を仮定する一般 square tail、有限体上の証明書から元 target への一般接続候補、一軸の零延長法の障害、deficit-one の別 perturbation 構成も[原稿入口 F19〜F22](submission_preparation_20261201/papers/ADDITIONAL_RESULTS_ENTRY_POINTS.md)へ追加した。未ビルドの候補は今回の20/73に含めず、既存R3が覆う結論は新しい到達範囲として数えない。

公開209ブランチを一覧化し、主要な研究系列の原稿・コード・CI を回収して、現在の本流との関係を調べた。枝の数を独立定理の数として扱わない。7×8×8 と7×9×9の完成 proof、本人の Erdős 1140 還元などは既に本流にあり、新規提出から外す。旧短縮候補の一部も、現在のより短い本流 proof に置き換わっている。

本文を確認した範囲、別作者のクレジット、統合済みと判断した根拠、なお実コードや接続の確認を要する項目は一覧内に明記する。

## 5. 完全性・提出状態の読み方

1. **ローカル Lean 受理**：実際のソースをコンパイルし、対象の公理依存を監査した。
2. **紙上の結果**：正確な仮定の下での原稿。全体の Lean 接続を完了した意味ではない。
3. **有限計算証明書**：記載した入力と範囲に対する厳密検算。無限の主張には別の還元が必要。
4. **上流 PR / 公式 CI / マージ**：それぞれ確認できた事実だけを記す。

今回の公開操作では自 fork の tree 作成が内部エラーとなり、Git による新 branch の push も、この環境に Git の認証設定がないため完了しなかった。GitHub 上の新しい commit・branch・PR の作成成功は確認できていない。コード・検証済み差分・ローカルで作成した Git bundle は保持する。以前の上流作成権限の 403 を別の認証で回避する処理は含めない。

全ファイルのサイズと SHA-256 は [MANIFEST.json](MANIFEST.json) / [SHA256SUMS](SHA256SUMS) に記録する。既存の著作権・出典・NOTICE は各原ソースに保持し、配布ライセンスは同梱の [LICENSE](LICENSE) を参照する。
