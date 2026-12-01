# 七枚 square family の正式還元候補

## 提出する一ファイル

`reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.lean`

PR の title も同じ ID の拡張子なしとする。本文は [PR_BODY.md](PR_BODY.md)、現在の main へ適用する差分は [submission.patch](submission.patch)。この単位では `reductions/` 内の上記一ファイルだけを commit する。検証用に複製した祖先は提出差分へ含めない。

[SUBMISSION.json](SUBMISSION.json) に repository、base、推奨する新 branch、title、二子 ID、source / patch の SHA256、本文と検証状態をまとめた。local branch `reduction/friedland-seven-square-r1-20261201` は作成時の main `31c30ca6899c6dd1a66b267570edeed880b662a1` から作成済みで、commit は `8d17c3c15051e77a943e28d1aa026e2736fbb73d`。remote branch / PR は未作成である。[submission.bundle](submission.bundle) と [bundle 検証記録](verification/local_bundle.json) を用意した。依頼に合わせ通常 PR とする設定である。通常の完全 `tools/check.sh` は実祖先を含めて exit0 / `accepted` となり、提出mainの公理監査も標準3公理のみで成功した。[段階別記録](verification/integrated_status.json) に初回の祖先ビルド失敗と、同じソースでの成功を分けて保持する。GitHub上のPR作成・CI受理はまだ完了していない。

## 対象と空き枠

元 target は `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`。別系統の `R1.H2.R1.H2` ではない。初回のmain比較 `6e235ef60c6eda226038e53a43595abe1f8640d2` から、最終取得main `e26322f602db05ee63eb5fc67dc7343af1391b23` まで、当該親・実祖先のblobは同一である。同 target の proof はなく、直接の R1/R2/R3 還元はいずれもない。新しい R1 は二子であり、2〜4 子・最大 3 還元という構造上の枠内にある。[ELIGIBILITY.json](ELIGIBILITY.json) に初回と最終確認を分けて保存した。

既存の根 R3 は Friedland 全体の別還元で、この target の直接の R3 枠ではない。現在の全 Friedland reduction を回収し、同じ七枚対他次元の分割が main にあるとは確認されなかった。元の fork draft PR #16 は現在の upstream main に対する一差分とは限らないため、その古い枝をそのまま PR 化せず、新しい main からこの一ファイルを適用する。

[最終main照合](../../verification/FINAL_MAIN_COMPATIBILITY.json) は2026-12-01 03:21 UTCに記録した。main `e26322f` とビルド基点 `31c30ca` の比較で、実祖先・catalog・CONTRIBUTING・VERIFY・lint・checkerとその補助ファイルは全て不変で、当該 target の直接R1は空いていた。checkout・source・checkerは変更していない。これはGit treeの構造確認であり、ライブqueue/leaseや未マージ競合PRの確認ではない。

ライブ eligibility URL への通常 GET は HTTP 403 だった。別資格や別経路でこの拒否を回避していない。リポジトリ内容による構造上の適格性と、ライブ queue/lease 状態の未確認を区別する。

own fork への通常の非強制 push は一回実行されたが、この環境に既存の Git 認証がなく、`could not read Username ... terminal prompts disabled`、exit128で終了した。[push記録](verification/fork_push.json) を保持した。remote branchの作成成功はなく、別認証の探索や変更もしていない。この認証未設定によるpush失敗は、上記のライブendpoint403とは別の障害である。

## 証明の範囲

H1 は全 `7×m×m`、`m≥7` の元の bounded integral tangent witness、H2 は `a≠7` の残りの square family。最終 theorem は `a=7` か否かで親に戻す。親が除外している `(7,8)` も H1 自体には含むことを明記する。その既知例を含める定義は元の fork source のままである。

今回の一ファイルから finite seed の証明は得られない。別の歴史的 CI は七つの base と五つの border から H1 全体へ進む条件付き定理を検証した。これは数学的な具体性を与えるが、この還元の新たな統合 Lean 検証とは別の記録である。

## 検証状態

- 元の fork source: `689daa75a39922e93d04f9fb0d29cf880744dbb6`、branch `oma/Arxiv0805-seven-square-official-pr-20261129`、2,422 bytes。
- 提出版: 数学的定義・主証明は同一。現在の静的 gate が禁止する `#print axioms main` 一行だけを取り除いた。
- [静的 lint](verification/static_lint.log): 成功。旧ソースへの拒否も [元ログ](verification/static_lint_original.log) に保持した。
- **通常の完全 `tools/check.sh` によるlocal統合検証は成功した。** [attempt_02_warm の判定](../../verification/friedland_integrated/attempt_02_warm/verdict.json) は `accepted`、[実行記録](../../verification/friedland_integrated/attempt_02_warm/run.json) は exit0、95.759秒、最大RSS 6,379,592 KiB。元の実祖先を含むmodule経路、guard、提出mainまで通り、mainの公理は `propext, Classical.choice, Quot.sound` のみである。検証前後で提出sourceとcheckerのhashは不変。
- 初回 [attempt_01](../../verification/friedland_integrated/attempt_01/run.json) は既存祖先 `R1.H2.R2`（4,291行）のLeanがexit1で終了し、checkerはexit2 / `fault`、その回は提出mainへ未到達だった。最初の原因はログ末尾から特定できず、**原因未確定のまま保持**する。
- 同一ソース・pin・設定での [祖先の完全ログ付き再実行](../../verification/friedland_integrated/ancestor_full_log/run.json) は exit0、609.257秒で成功。その後の完全checker成功を上記の最終判定とする。祖先単独の成功だけを提出mainの受理と見なしたものではない。履歴は [段階別記録](verification/integrated_status.json) に保存した。localのkernel受理と、未完了のGitHub CI受理を区別する。
- [必要 module chain](verification/module_chain.json): 上流 R1、R1.H2.R2、R1.H2.R2.H1.R1 と新しい一ファイル。
- [歴史的 conditional CI 概要](../../source/other_math/seven_family_ci_summary.json)、[完全ログ](../../source/other_math/seven_family_ci_log.log)、[正確な source](../../source/other_math/recovered_git/seven_family/diagnostics/SevenSquareFamilyClosure.lean)。

## 条件付き七枚 closure の有限仮定

| Base | 点数 | 必要な border |
|---:|---:|---|
| m=7 | 19 | なし |
| m=8 | 22 | なし |
| m=9 | 25 | `Border 7 9 2 25 7` |
| m=15 | 45 | `Border 7 15 2 45 7` |
| m=85 | 289 | `Border 7 85 2 289 7` |
| m=10 | 28 | `Border 7 10 2 28 7` |
| m=28 | 90 | `Border 7 28 2 90 7` |

`Cross 7 2 7` は別の一般 cross 補題から得る。9〜13、15〜83、85 以上の奇数幅、および 10〜26、28 以上の偶数幅で、期待階数の式を切り替える。83→85 の点数増分が 6 になる問題は 85 seed を別に置くことで処理する。この表の全項を新規に証明済みという意味ではない。

後続の [12入力のsource・型・CI対応表](../../papers/SEVEN_SLICE_CERTIFICATE_SUBMISSION.md) では、実際に受理済みの有限入力と、s28/b10/b28/b85の未受理有限kernel義務、別source-unitを共同統合する作業を区別した。これは現在の二子還元そのものの受理記録ではない。
