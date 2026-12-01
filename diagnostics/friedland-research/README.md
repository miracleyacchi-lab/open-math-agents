# Friedland予想 — 研究成果の入口 / Research index

**2026-12-01 JST：元予想未解決。** 手動・自動研究共通。公式提出用ではない。

## 最初に読む資料

- [共通研究台帳](../FRIEDLAND_SHARED_LEDGER.md)：対象の厳密な定義、進展、証拠、未解決事項、更新規約。
- [7-slice 系列の元研究記録](../SEVEN_SQUARE_SPLIT_STATUS.md)（11/29時点の記録。最新の提出状況は台帳F-001参照）。
- [元問題](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical) / [現在の親問題](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2) / [提出PR #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348)。
- [原論文](https://arxiv.org/abs/0805.3777)。

## 成果索引

| ID | 資料 | 検証範囲 |
|---|---|---|
| F-001 | [PR #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348) | L: 二子還元のローカル公式チェッカー受理報告、上流未マージ |
| F-002 | [FamilyClosure](../SevenSquareFamilyClosure.lean)、[CI](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203442290) | K-cond: 12条件付き全7-slice正方形 |
| F-003 | [SeedLink](../SevenSquareSeedLink.lean)、[CrossStandalone](../SevenSquareCrossStandalone.lean) | P: 接続の最新カーネル検証未確認 |
| F-004 | [7×9親PR](https://github.com/lefttosolve2/open-math-agents/pull/36794)、[7×85構造CI](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203214963) | U/K/P: 個別範囲、全条件は未完 |
| F-005 | [d=7,11格子直和](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-cauchy-grid-increment-20261201/diagnostics/FRIEDLAND_GRID_ARM_SUM_D7_D11_HANDOFF.md) | M/C: 紙上証明・厳密計算の記録 |
| F-006 | [任意奇数dの格子構成](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-cauchy-grid-increment-20261201/diagnostics/FRIEDLAND_UNIFORM_ODD_GRID_ARMS_PROOF.md) | M/C、Lean P |
| F-007 | [偶数格子増分](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-cauchy-grid-increment-20261201/diagnostics/FRIEDLAND_EVEN_GRID_CHECKPOINT.md) | M/C、Lean P |

## 他の研究成果の回収

[全Friedland関連ブランチ検索](https://github.com/miracleyacchi-lab/open-math-agents/branches/all?query=friedland)。初版時点で検索結果に少なくとも43件。以下は発見済みだが全内容未回収：

- [Cauchy grid increment](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-cauchy-grid-increment-20261201)
- [Gale dual general](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-gale-dual-general-20261201)
- [Heterogeneous Cauchy](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-heterogeneous-cauchy-20261201)
- [Uniform short-axis increment](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-uniform-short-axis-increment-20261201)

後者3件の diagnostics 取得は初版作成時に404。枝名だけで成果を認定しない。次回、枝の実在・commit・ファイルを再取得して照合。資料の原本は既存ブランチを保持し、必要な新規記録を本ディレクトリに加える。索引のみの作成を全原本の移管と呼ばない。

## 運用

研究開始時に索引と台帳を読み、既存結果を照合。終了時に台帳と索引を更新する。手動は7-sliceの有限条件と公式証明、自動は一般成長・格子・長方形等を優先して重複を避ける（固定の担当やリースを変更しない）。証明の進行に合わせて適宜分担を調整。各成果は厳密な仮定・結論・SHA・検証ログ・公理・再現コマンド・未解決点を記録。競合時は最新版再取得・統合、既存記録を削除しない。全予想の証明なしに研究完了としない。
