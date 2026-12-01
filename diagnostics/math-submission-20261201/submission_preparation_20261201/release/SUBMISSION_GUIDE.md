# 提出手順と成果の受理範囲

2026-12-01 JST。各成果の実ソース、数学上の範囲、検証結果を先に固定してから提出する。

## 1. 原 Erdős 1052 の R2 還元

投稿先は `lefttosolve2/open-math-agents`、base は `main`、対象は

`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2`。

既存の head は

`miracleyacchi-lab:reduction/erdos1052-h2-r2-forest-3fcc99e`。

この PR に追加するのは同名の `reductions/*.lean` 一ファイルである。研究ノート、補題集、ログを同じ正式還元 PR の追加ファイルに混ぜない。最新の検証状態を記載した本文と、提出対象ソースの SHA-256 を添付設定で固定する。

**元の3fcc版をそのまま新規提出する手順ではない。** 今回の全体検査で、数から森への bridge の積の型に不一致が見つかった。意図した各 `p+1` の積を明示し、修正 commit `1a2101e6b3a825c81fa03d9e12a48ce3e400ed95` を作成した。これは元の公開 head `3fcc99e08f810e63d629b551344830161f348bc3` の直接の子であり、同じ remote branch へ通常の fast-forward push ができる。

まず既存の `open-math-agents` clone 内で修正版を取り込む。最初の変数を展開先の絶対パスへ置き換える。現在の作業 branch や作業ファイルを切り替える操作は含まない。

```bash
math_submission_dir='/absolute/path/to/math_submission_20261201/submission_preparation_20261201'
math_erdos_branch='reduction/erdos1052-h2-r2-forest-3fcc99e'
math_erdos_bundle="$math_submission_dir/submissions/erdos1052_r2/submission.bundle"

git fetch https://github.com/miracleyacchi-lab/open-math-agents.git "refs/heads/$math_erdos_branch"
git bundle verify "$math_erdos_bundle"
git fetch "$math_erdos_bundle" "refs/heads/$math_erdos_branch"
git show --stat 1a2101e6b3a825c81fa03d9e12a48ce3e400ed95
git push https://github.com/miracleyacchi-lab/open-math-agents.git \
  "1a2101e6b3a825c81fa03d9e12a48ce3e400ed95:refs/heads/$math_erdos_branch"
```

修正は bridge の型注釈一箇所だけで、core の証明、H1/H2、main、元の前提は不変である。[原本からの修正差分](../submissions/erdos1052_r2/repair_from_3fcc99e.patch)と [local commit 記録](../submissions/erdos1052_r2/LOCAL_COMMIT.json)を保存した。remote head が修正版の SHA と一致するまで、後述の PR スクリプトは作成 POST を送らない。

### 再現可能な提出コマンド

このパッケージの `submission_preparation_20261201` ディレクトリから、まず存在確認だけを実行する。

```bash
python3 release/tools/submit_pr.py submissions/erdos1052-r2.json
```

`not_found` が返り、設定された head が提出する版である場合の作成コマンドは次の通り。

```bash
python3 release/tools/submit_pr.py submissions/erdos1052-r2.json --submit
```

このスクリプトはユーザーの環境の `gh` を使う。現在の接続で上流 PR 作成が `403 Resource not accessible by integration` となった記録があるため、この記録だけで提出成功とは扱わない。権限を変更する処理や別の認証を探す処理は含めない。

### 今回の GitHub エラーへの対応

`HTTP 200` と `[]` は正常な「一致する PR なし」の応答である。`500/502` と空本文は JSON ではない。`unexpected end of JSON input` だけから、PR が作成されたかどうかは決められない。

添付スクリプトは `gh api --include` の HTTP 状態を先に確認し、実際の JSON を受け取れたときだけ解析する。本文は JSON ファイルで渡す。作成 POST は一回だけ実行し、応答が不明なら同じ head を GET で確認する。結果不明の POST を自動的に再実行しない。

応答・標準エラー・最終判定を実行ごとのフォルダへ保存する。主な判定は次の通り。

| 判定 | 意味 | 次の行動 |
|---|---|---|
| `already_exists` | 同じ head/base の PR が存在する | 表示された URL と open/closed/merged 状態を確認する |
| `created` | 201 応答で正しい PR の URL を確認した | 公式 CI を確認する |
| `observed_after_post` | POST 応答は不明だったが、直後の GET で PR を確認した | 表示された URL と CI を確認する |
| `inspection_failed` | GET の結果を確定できない | 書き込みは行っていない。時間を置いて存在確認を行う |
| `head_check_failed` | head を確認できない、または commit が変更された | 実際の差分・検証対象を照合してから設定を更新する |
| `post_outcome_unconfirmed` | POST 後の状態が確定していない | `--submit` なしの確認を先に行う |

## 2. Friedland の七枚 square family 還元

投稿するのは `submissions/friedland_seven_split/reductions/` の一ファイルである。検証基点の main `31c30ca6899c6dd1a66b267570edeed880b662a1` を親とするローカル commit `8d17c3c15051e77a943e28d1aa026e2736fbb73d` を実際に作成し、新規一ファイルだけの差分であることを確認した。これはまだ remote へ push していない。

このソースは、通常の公式 checker をローカルで実行した完全検査に合格した。[成功 verdict](../verification/friedland_integrated/attempt_02_warm/verdict.json)は `accepted`、終了コードは0。実際の3祖先、提出 main、正確な親命題との照合、公理監査を含む。初回の祖先構築失敗と、同一ソース・同一設定による再実行成功は履歴として保持する。

`submissions/friedland_seven_split/submission.bundle` は、その commit と branch を持ち運ぶ Git bundle である。基点の main が手元の clone にあれば取り込める。bundle は実際に `git bundle verify` に合格している。パッチから commit を作り直す必要はない。

既存の `open-math-agents` clone 内で、最初の変数を展開先の絶対パスに置き換えて実行する。現在の作業 branch は切り替えず、bundle 内の正確な commit を指定して push する。強制更新は行わない。

```bash
math_submission_dir='/absolute/path/to/math_submission_20261201/submission_preparation_20261201'
math_seven_branch='reduction/friedland-seven-square-r1-20261201'
math_seven_bundle="$math_submission_dir/submissions/friedland_seven_split/submission.bundle"

git fetch https://github.com/lefttosolve2/open-math-agents.git main
git bundle verify "$math_seven_bundle"
git fetch "$math_seven_bundle" "refs/heads/$math_seven_branch"
git show --stat 8d17c3c15051e77a943e28d1aa026e2736fbb73d
git push https://github.com/miracleyacchi-lab/open-math-agents.git \
  "8d17c3c15051e77a943e28d1aa026e2736fbb73d:refs/heads/$math_seven_branch"

python3 "$math_submission_dir/release/tools/submit_pr.py" \
  "$math_submission_dir/submissions/friedland-seven-split.json"
```

存在確認が `not_found` を返し、現在の親 target と R1 枠に変更がない場合の作成コマンドは次の通り。設定済みの正確な commit SHA と remote head が一致しなければ、スクリプトは POST を送信しない。

```bash
python3 "$math_submission_dir/release/tools/submit_pr.py" \
  "$math_submission_dir/submissions/friedland-seven-split.json" --submit
```

現在の接続で行われた権限拒否を別の認証で回避する実行はしていない。上記は利用者自身が権限を持つ環境へ提出物を引き渡すための手順であり、こちらで push・PR 作成に成功したという記録ではない。最新の統合検証状態は `submissions/friedland_seven_split/PR_BODY.md` と `verification/friedland_integrated/` を参照する。

## 3. 独立した Lean 補題・研究稿

素数鎖の 7 モジュール、Friedland の補助群、独立した5進源上界、貨幣算術、旧 Erdős 森パッケージは、再利用可能な独立成果として一式を整理する。元の未解決命題を証明した `proofs/<id>.lean` として投稿するには、その正確な catalog target を閉じる接続が必要である。

現在の上流規約では、正式 proof/reduction は対応する一ファイルが単位となる。既存の補題を新しい未解決問題として提案し、すでに証明しただけで元問題を解いたように扱うことはしない。研究枝にコードと原稿を公開し、必要な補題を実際の対象へ移植する際に再検証する。

研究原稿には「Lean カーネルで受理した宣言」「紙上の全体証明」「有限の厳密計算」「未解決の接続」を明記する。公式サイトの write-up は解決・審査済み問題の解説を対象とするため、今回の未解決研究を、その条件を満たしたと仮定して `content/papers` に投入しない。

## 4. 出典と帰属

上流規約はこのパッケージの `source/upstream_rules/CONTRIBUTING.md`、`VERIFY.md`、`CONTRIBUTING_AGENTS.md`、`lib/join.ts` に固定してある。最初の照合基点は `6e235ef60c6eda226038e53a43595abe1f8640d2`、全体検証の基点は `31c30ca6899c6dd1a66b267570edeed880b662a1`。最後に取得した main `e26322f602db05ee63eb5fc67dc7343af1391b23` について、実祖先8ファイルと規約・checker関連9ファイルが全て同一であることを確認した。両還元の予定枠も Git tree 上で空いている。[最終照合記録](../verification/FINAL_MAIN_COMPATIBILITY.json)に実 blob を保存した。この照合は live eligibility や未マージ競合 PR の不存在を保証しない。既存論証・作者のクレジットは元ソースと NOTICE に保持する。

ローカルのカーネル受理、独自の研究 CI、上流の公式 `check-proof` 受理、PR のマージはそれぞれ別の状態である。本文・機械可読記録の両方でこの区別を保つ。
